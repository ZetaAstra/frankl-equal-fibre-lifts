import GadgetInterface

namespace Zeta.Configuration
noncomputable section
namespace BlockLift
variable {F : Family} {U : Finset Nat} {r : ℝ} (b : BlockLift U F r)

theorem event_card (T : Family) (ht : T ⊆ F) :
    (b.rows.filter fun B => b.decode B ∈ T).card = T.card * b.mult := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _a ∈ T, b.mult := Finset.sum_congr rfl (fun A hA => b.fiber A (ht hA))
    _ = _ := by simp

theorem row_card : b.rows.card = F.card * b.mult := by
  have h := b.event_card F (fun _ ha => ha)
  rwa [Finset.filter_true_of_mem b.into] at h

theorem trace_event_card (P : Finset Nat → Prop) [DecidablePred P] :
    (b.rows.filter fun A => P (A ∩ U)).card =
      (F.filter fun A => P (A ∩ U)).card * b.mult := by
  rw [← b.event_card _ (Finset.filter_subset _ _)]
  congr 1
  apply Finset.filter_congr
  intro A hA
  simp [b.trace A hA, b.into A hA]

theorem marked_count (x : Nat) (hx : x ∈ U) :
    (b.rows.filter fun A => x ∈ A).card = (F.filter fun A => x ∈ A).card * b.mult := by
  simpa [hx] using b.trace_event_card (fun A => x ∈ A)

theorem surjective_on_rows {A : Finset Nat} (ha : A ∈ F) :
    ∃ B ∈ b.rows, b.decode B = A := by
  have h := b.mult_pos
  rw [← b.fiber A ha, Finset.card_pos] at h
  obtain ⟨B,hB⟩ := h
  exact ⟨B,Finset.mem_filter.mp hB⟩

theorem uc_rows (hF : UC F) : UC b.rows := by
  refine ⟨?_,b.closed⟩
  obtain ⟨x,hx⟩ := hF.1
  obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
  by_contra hnone
  have empty_rows : ∀ B ∈ b.rows, B = ∅ := by
    intro B hB
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    exact fun i hi => hnone ⟨i,Finset.mem_biUnion.mpr ⟨B,hB,hi⟩⟩
  obtain ⟨B,hB,hd⟩ := b.surjective_on_rows hA
  have hempty : ∅ ∈ b.rows := (empty_rows B hB) ▸ hB
  have heF := (b.pure ∅ (Finset.empty_subset U)).mp hempty
  obtain ⟨D,hD,hdD⟩ := b.surjective_on_rows heF
  rw [empty_rows B hB] at hd
  rw [empty_rows D hD] at hdD
  rw [← hd, hdD] at hxA
  exact (Finset.not_mem_empty x) hxA

theorem trace_probability (P : Finset Nat → Prop) [DecidablePred P] :
    ((b.rows.filter fun A => P (A ∩ U)).card : ℝ) / b.rows.card =
      ((F.filter fun A => P (A ∩ U)).card : ℝ) / F.card := by
  rw [b.trace_event_card, b.row_card, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast b.mult_pos.ne')

theorem admissible_peak {C : Family} (b : BlockLift (support C) F r)
    (hc : (support C).Nonempty) (hF : admissible C F) :
    admissible C b.rows ∧ globalPeak b.rows ≤ max (localPeak C F) r := by
  have hsub : C ⊆ b.rows := by
    intro A hA
    exact (b.pure A (fun x hx => Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)).mpr (hF.2 hA)
  obtain ⟨z,hz⟩ := hc
  obtain ⟨A,hA,hzA⟩ := Finset.mem_biUnion.mp hz
  have hs : (support b.rows).Nonempty := ⟨z, Finset.mem_biUnion.mpr ⟨A,hsub hA,hzA⟩⟩
  refine ⟨⟨⟨hs,b.closed⟩,hsub⟩,?_⟩
  have hN : (0:ℝ) < F.card := by exact_mod_cast (Finset.card_pos.mpr ⟨A,hF.2 hA⟩)
  have hG : (0:ℝ) < b.rows.card := by exact_mod_cast (Finset.card_pos.mpr ⟨A,hsub hA⟩)
  obtain ⟨x,hx,hmax⟩ := (support b.rows).exists_max_image
     (fun x => (b.rows.filter fun B => x ∈ B).card) hs
  have he : (support b.rows).sup (fun x => (b.rows.filter fun B => x ∈ B).card) =
        (b.rows.filter fun B => x ∈ B).card :=
    le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun x => (b.rows.filter fun B => x ∈ B).card) hx)
  unfold globalPeak peak
  rw [he]
  by_cases hu : x ∈ support C
  · apply le_trans _ (le_max_left _ _)
    unfold localPeak peak
    rw [b.marked_count x hu, b.row_card, Nat.cast_mul, Nat.cast_mul]
    have hm : (0:ℝ) < b.mult := by exact_mod_cast b.mult_pos
    rw [mul_div_mul_right _ _ hm.ne']
    apply div_le_div_of_nonneg_right _ hN.le
    exact_mod_cast (Finset.le_sup (f := fun x => (F.filter fun B => x ∈ B).card) hu)
  · exact ((div_le_iff₀ hG).mpr (b.outside x hu)).trans (le_max_right _ _)

#print axioms event_card
#print axioms trace_event_card
#print axioms surjective_on_rows
#print axioms uc_rows
#print axioms trace_probability
#print axioms admissible_peak
end BlockLift
end
end Zeta.Configuration
