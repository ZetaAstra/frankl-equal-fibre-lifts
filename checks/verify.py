"""Rebuild the paper's Lean sources and replay their declarations in the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN_COMMIT = "dc2533473114eb8656439ff2b9335209784aa640"
MATHLIB = "809c3fb3b5c8f5d7dace56e200b426187516535a"
MODULES = (
    "ConfigurationReduction", "UpperTrim", "GadgetInterface", "GadgetParameters",
    "RelabelGadget", "BlockSubstitution", "LiftConsequences", "SparseGadget",
    "ConfigurationLift", "TraceOptimum",
)
KEY_THEOREMS = (
    "Zeta.Sparse.balanced_gadget", "Zeta.Configuration.equal_fibre_lift",
    "Zeta.Configuration.BlockLift.trace_probability",
    "Zeta.Configuration.configuration_inf", "Zeta.Configuration.realizable_trace_inf",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|"
                       r"extern|native_decide|ofReduceBool|ofReduceNat)\b")


def output(args, **kwargs):
    return subprocess.check_output(args, text=True, encoding="utf-8", **kwargs).strip()


def git_head(path):
    # A detached HEAD can be read even in an offline read-only checkout.
    head = path / ".git" / "HEAD"
    if head.is_file():
        value = head.read_text(encoding="ascii").strip()
        if re.fullmatch("[a-f0-9]{40}", value):
            return value
    return output(["git", "-C", str(path), "rev-parse", "HEAD"])


def audit_source(external):
    modules = ", ".join("`" + name for name in MODULES)
    imports = ", ".join("{ module := `" + name + " }" for name in sorted(external))
    return (
        "import TraceOptimum\nimport Lean.Replay\nimport Lean.Util.CollectAxioms\n"
        "open Lean in\nrun_cmd do\n"
        f"  let project : Array Name := #[{modules}]\n"
        f"  let deps : Array Import := #[{imports}]\n" + r"""
  let env ← getEnv
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen := 0
  let mut wrappers := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if project.contains modName then
      seen := seen + 1
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          unless ci.name.isInternal do throwError "unsafe or partial project declaration {ci.name}"
          wrappers := wrappers + 1
          continue
        if let .axiomInfo _ := ci then throwError "project axiom {ci.name}"
        decls := decls.insert ci.name ci
        if let .thmInfo _ := ci then
          let used ← collectAxioms ci.name
          for ax in used do
            unless allowed.contains ax do throwError "unexpected axiom {ax} in {ci.name}"
          logInfo m!"AUDIT {ci.name} [{String.intercalate ", " (used.toList.map toString)}]"
  unless seen == project.size do throwError "not all project modules are in the import closure"
  let base ← importModules deps {} 0
  for (n, _) in decls.toList do
    if base.contains n then throwError "project declaration {n} already present in replay base"
  let (_, allUsed) := ((decls.toList.forM fun (n, _) => CollectAxioms.collect n).run env).run {}
  for ax in allUsed.axioms do
    unless allowed.contains ax do throwError "unexpected axiom {ax} in project declarations"
  let checked ← base.replay decls
  for (n, _) in decls.toList do
    unless checked.contains n do throwError "project declaration {n} missing after replay"
  logInfo m!"Generated runtime declarations (internal unsafe or partial names) outside the kernel replay: {wrappers}"
  logInfo m!"KERNEL REPLAY {decls.size} declarations from {seen} modules"
""")


def verify(mathlib, launcher, report):
    tool = shutil.which(launcher)
    if tool is None:
        raise ValueError(f"Lean executable unavailable: {launcher}")
    prefix = Path(output([tool, "--print-prefix"], cwd=ROOT))
    binary = (prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")).resolve(strict=True)
    version = output([str(binary), "--version"])
    if output([str(binary), "--githash"]) != LEAN_COMMIT:
        raise ValueError(f"Unexpected Lean toolchain: {version}")
    report(version)
    report(f"Lean commit {LEAN_COMMIT}")
    if git_head(mathlib) != MATHLIB:
        raise ValueError("Mathlib checkout does not match the pinned revision")
    report(f"Mathlib commit {MATHLIB}")
    lock = (mathlib / "lake-manifest.json").read_text(encoding="utf-8")
    if hashlib.sha256(lock.encode()).hexdigest() != "84f3a2208bd6a7489ca77d78cbbfdad4700f7265c8997998279c82c4d98b138b":
        raise ValueError("Mathlib dependency manifest differs from the pinned lockfile")
    manifest = json.loads(lock)
    libraries = [mathlib / ".lake/build/lib"]
    for package in manifest["packages"]:
        checkout = mathlib / manifest["packagesDir"] / package["name"]
        actual = git_head(checkout)
        if actual != package["rev"]:
            raise ValueError(f"Revision mismatch for {package['name']}")
        report(f"{package['name']} commit {actual}")
        libraries.append(checkout / ".lake/build/lib")
    sources = ROOT / "lean"
    if set(path.stem for path in sources.glob("*.lean")) != set(MODULES):
        raise ValueError("The Lean directory does not match the verification inventory")
    external = set()
    audit_names = set()

    with tempfile.TemporaryDirectory(prefix="zeta-replay-") as folder:
        work = Path(folder)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [work, *libraries])
        env["PATH"] = str(binary.parent) + os.pathsep + env.get("PATH", "")
        report("Fresh temporary source directory. All project modules use --trust=0.")
        def run(args):
            result = subprocess.run([str(binary), "--trust=0", "-DwarningAsError=true", *args],
                                    cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            if result.stdout.strip():
                report(result.stdout.rstrip())
            report(f"exit {result.returncode}")
            if result.returncode or re.search(r"(?i)\bwarning:|\bsorryAx\b", result.stdout):
                raise ValueError(f"Lean check failed: {args[-1]}")
            return result.stdout

        for module in MODULES:
            file = module + ".lean"
            src = sources / file
            code = src.read_text(encoding="utf-8-sig")
            bad = FORBIDDEN.search(code)
            if bad:
                raise ValueError(f"Prohibited token {bad[0]} in {file}")
            for dep in re.findall(r"(?m)^import\s+([\w.]+)\s*$", code):
                if dep not in MODULES:
                    if not dep.startswith("Mathlib."):
                        raise ValueError(f"Unexpected non-project import {dep}")
                    external.add(dep)
            shutil.copyfile(src, work / file)
            report(f"\n{file} SHA256 {hashlib.sha256(src.read_bytes()).hexdigest()}")
            run(["-o", module + ".olean", file])

        audit = work / "KernelAudit.lean"
        audit.write_text(audit_source(external), encoding="utf-8")
        report("\nAuditing all project theorems and replaying all safe project declarations over pinned dependencies.")
        transcript = run([audit.name])
        for name, names in re.findall(r"(?m)^AUDIT (\S+) \[([^\]]*)\]$", transcript):
            axioms = {s.strip() for s in names.split(",") if s.strip()}
            if axioms - ALLOWED:
                raise ValueError(f"Unexpected axiom for {name}: {axioms - ALLOWED}")
            audit_names.add(name)
        if set(KEY_THEOREMS) - audit_names:
            raise ValueError("Missing principal theorem in the kernel environment audit")
        if not re.search(rf"(?m)^KERNEL REPLAY [1-9]\d* declarations from {len(MODULES)} modules$", transcript):
            raise ValueError("Missing complete kernel replay")
        report(f"PASS. {len(MODULES)} modules compiled, {len(audit_names)} theorem axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True, help="Compiled, pinned Mathlib checkout")
    parser.add_argument("--lean", default="lean", help="Lean 4.12.0 executable or launcher")
    parser.add_argument("--log", type=Path, default=ROOT / "verification/lean.log")
    args = parser.parse_args()
    args.log.parent.mkdir(parents=True, exist_ok=True)
    sys.stdout.reconfigure(errors="backslashreplace")
    with args.log.open("w", encoding="utf-8", newline="\n") as log:
        def report(line):
            print(line, file=log, flush=True)
            print(line, flush=True)
        try:
            verify(args.mathlib.resolve(), args.lean, report)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            report(f"FAIL. {exc}")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())





