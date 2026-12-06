import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Card

namespace Zeta.UpperTrim

variable {α : Type*} [DecidableEq α]
abbrev Rows (α : Type*) := Finset (Finset α)
def UpperIn (P U : Rows α) : Prop :=
  ∀ X ∈ U, ∀ Y ∈ P, X ⊆ Y → Y ∈ U

/-- Trim an upper layer while prescribing its new cardinality exactly. -/
theorem trim (P W : Rows α) (hw : UpperIn P W) (k : Nat) (hk : k ≤ W.card) :
    ∃ U ⊆ W, U.card = k ∧ UpperIn P U := by
  classical
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp [UpperIn]⟩
  | succ k ih =>
    obtain ⟨U, hus, hu, hup⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
    have hn : (W \ U).Nonempty := Finset.sdiff_nonempty.mpr (by
      intro hs
      have hc := Finset.card_le_card hs
      omega)
    obtain ⟨X, hx, hmax⟩ := (W \ U).exists_max_image Finset.card hn
    obtain ⟨hxw, hxu⟩ := Finset.mem_sdiff.mp hx
    refine ⟨insert X U, Finset.insert_subset hxw hus, ?_, ?_⟩
    · rw [Finset.card_insert_of_not_mem hxu, hu]
    · intro A ha Y hyp hay
      rcases Finset.mem_insert.mp ha with rfl | hau
      · by_cases hyu : Y ∈ U
        · exact Finset.mem_insert_of_mem hyu
        · have hy := Finset.mem_sdiff.mpr ⟨hw _ hxw _ hyp hay, hyu⟩
          exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le hay (hmax _ hy)).symm)
      · exact Finset.mem_insert_of_mem (hup _ hau _ hyp hay)

/-- For a union-closed ambient family the trimmed high layer absorbs every
ambient row under union, so it can be paired with an equally large low layer. -/
theorem absorbing_layer (P W L : Rows α) (hp : ∀ A ∈ P, ∀ B ∈ P, A ∪ B ∈ P)
    (hs : W ⊆ P) (hw : UpperIn P W) (hk : L.card ≤ W.card)
    (hd : Disjoint L W) :
    ∃ U ⊆ W, U.card = L.card ∧ Disjoint L U ∧
      ∀ A ∈ U, ∀ B ∈ P, A ∪ B ∈ U := by
  obtain ⟨U,hw',hcard,hupper⟩ := trim P W hw L.card hk
  exact ⟨U,hw',hcard,hd.mono_right hw',fun A hA B hB =>
    hupper A hA _ (hp _ (hs (hw' hA)) _ hB) Finset.subset_union_left⟩

#print axioms trim
#print axioms absorbing_layer
end Zeta.UpperTrim
