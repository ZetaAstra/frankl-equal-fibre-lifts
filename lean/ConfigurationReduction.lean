import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/- Private partial formalization. The equal-fibre construction remains a hypothesis
of the reduction lemma. Finite labelled ground sets are encoded inside Nat. -/
namespace Zeta.Configuration
noncomputable section

abbrev Family := Finset (Finset Nat)
def support (F : Family) := F.biUnion id
def UC (F : Family) : Prop :=
  (support F).Nonempty ∧ ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def admissible (C F : Family) : Prop := UC F ∧ C ⊆ F
def peak (F : Family) (U : Finset Nat) : ℝ :=
  ((U.sup fun x => (F.filter fun A => x ∈ A).card : Nat) : ℝ) / F.card
def globalPeak (F : Family) := peak F (support F)
def localPeak (C F : Family) := peak F (support C)

def allValues : Set ℝ := {v | ∃ F, UC F ∧ globalPeak F = v}
def extValues (C : Family) : Set ℝ :=
  {v | ∃ F, admissible C F ∧ globalPeak F = v}
def locValues (C : Family) : Set ℝ :=
  {v | ∃ F, admissible C F ∧ localPeak C F = v}

theorem peak_nonneg (F : Family) (U : Finset Nat) : 0 ≤ peak F U :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem powerset_admissible (C : Family) (hc : (support C).Nonempty) :
    admissible C (support C).powerset := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x,hx⟩ := hc
    exact ⟨x, Finset.mem_biUnion.mpr
      ⟨support C, Finset.mem_powerset.mpr (fun _ ha => ha), hx⟩⟩
  · intro A hA B hB
    exact Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
  · intro A hA
    exact Finset.mem_powerset.mpr (fun x hx => Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)

theorem peak_le_global {C F : Family} (h : C ⊆ F) : localPeak C F ≤ globalPeak F := by
  have hsub : support C ⊆ support F := by
    intro x hx
    obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨A,h hA,hxA⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.sup_mono hsub

theorem configuration_inf_of_lift (C : Family)
    (hc : (support C).Nonempty)
    (lift : ∀ F H, admissible C F → UC H → ∀ ε : ℝ, 0 < ε →
      ∃ G, admissible C G ∧ globalPeak G ≤ max (localPeak C F) (globalPeak H + ε)) :
    sInf (extValues C) = max (sInf allValues) (sInf (locValues C)) := by
  let F0 := (support C).powerset
  have h0 : admissible C F0 := powerset_admissible C hc
  have ha : allValues.Nonempty := ⟨_, F0, h0.1, rfl⟩
  have hl : (locValues C).Nonempty := ⟨_, F0, h0, rfl⟩
  have he : (extValues C).Nonempty := ⟨_, F0, h0, rfl⟩
  have ba : BddBelow allValues := by
    refine ⟨0, ?_⟩
    rintro v ⟨F, _, rfl⟩
    exact peak_nonneg _ _
  have bl : BddBelow (locValues C) := by
    refine ⟨0, ?_⟩
    rintro v ⟨F, _, rfl⟩
    exact peak_nonneg _ _
  have be : BddBelow (extValues C) := by
    refine ⟨0, ?_⟩
    rintro v ⟨F, _, rfl⟩
    exact peak_nonneg _ _
  apply le_antisymm
  · by_contra! hh
    obtain ⟨t, ht, ht'⟩ := exists_between hh
    obtain ⟨_, ⟨F,hF,rfl⟩,hf⟩ := exists_lt_of_csInf_lt hl
      ((le_max_right _ _).trans_lt ht)
    obtain ⟨_, ⟨H,hH,rfl⟩,hh'⟩ := exists_lt_of_csInf_lt ha
      ((le_max_left _ _).trans_lt ht)
    obtain ⟨G,hG,hg⟩ := lift F H hF hH (t-globalPeak H) (sub_pos.mpr hh')
    have hs : sInf (extValues C) ≤ globalPeak G := csInf_le be ⟨G,hG,rfl⟩
    have hgt : globalPeak G ≤ t := hg.trans (max_le hf.le (by linarith))
    exact (not_le.mpr ht') (hs.trans hgt)
  · apply le_csInf he
    rintro v ⟨F,hF,rfl⟩
    apply max_le
    · exact csInf_le ba ⟨F,hF.1,rfl⟩
    · exact (csInf_le bl ⟨F,hF,rfl⟩).trans (peak_le_global hF.2)

#print axioms peak_le_global
#print axioms powerset_admissible
#print axioms configuration_inf_of_lift
end
end Zeta.Configuration
