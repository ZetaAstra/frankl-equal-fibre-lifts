import ConfigurationLift

namespace Zeta.Configuration
noncomputable section
open scoped Classical

/-- Probability of a marked event under the uniform law on the rows. -/
def markedProbability (U : Finset ℕ) (F : Family) (P : Finset ℕ → Prop) : ℝ :=
  ((F.filter fun A => P (A ∩ U)).card : ℝ) / F.card

/-- Peaks of nontrivial union-closed families with the prescribed marked law
    and exactly the same members wholly contained in the marked set. -/
def traceValues (U : Finset ℕ) (F : Family) : Set ℝ :=
  {v | ∃ G, UC G ∧ (∀ P, markedProbability U G P = markedProbability U F P) ∧
    (∀ A ⊆ U, A ∈ G ↔ A ∈ F) ∧ globalPeak G = v}

private def occurrenceProbability (F : Family) (x : ℕ) : ℝ :=
  ((F.filter fun A => x ∈ A).card : ℝ) / F.card

private theorem point_le_peak (F : Family) {U : Finset ℕ} {x : ℕ} (hx : x ∈ U) :
    occurrenceProbability F x ≤ peak F U := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.le_sup (f := fun z => (F.filter fun A => z ∈ A).card) hx)

private theorem peak_le_of_points (F : Family) (U : Finset ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ U, occurrenceProbability F x ≤ a) : peak F U ≤ a := by
  by_cases hU : U.Nonempty
  · obtain ⟨x,hx,hmax⟩ := U.exists_max_image (fun z => (F.filter fun A => z ∈ A).card) hU
    have he : U.sup (fun z => (F.filter fun A => z ∈ A).card) =
        (F.filter fun A => x ∈ A).card :=
      le_antisymm (Finset.sup_le hmax)
        (Finset.le_sup (f := fun z => (F.filter fun A => z ∈ A).card) hx)
    simpa only [peak, he, occurrenceProbability] using h x hx
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hU,peak] using ha

private theorem real_card_pos {F : Family} (hF : UC F) : 0 < (F.card : ℝ) := by
  obtain ⟨x,hx⟩ := hF.1
  obtain ⟨A,hA,_⟩ := Finset.mem_biUnion.mp hx
  exact_mod_cast Finset.card_pos.mpr ⟨A,hA⟩

private theorem point_event (F : Family) {U : Finset ℕ} {x : ℕ} (hx : x ∈ U) :
    markedProbability U F (fun A => x ∈ A) = occurrenceProbability F x := by
  simp [markedProbability,occurrenceProbability,hx]

private theorem lift_peak {F : Family} {U : Finset ℕ} {r : ℝ} (b : BlockLift U F r)
    (hF : UC F) : globalPeak b.rows ≤ max (peak F U) r := by
  apply peak_le_of_points b.rows (support b.rows) ((peak_nonneg F U).trans (le_max_left _ _))
  intro x _
  by_cases hx : x ∈ U
  · have he : occurrenceProbability b.rows x = occurrenceProbability F x := by
      unfold occurrenceProbability
      rw [b.marked_count x hx,b.row_card,Nat.cast_mul,Nat.cast_mul]
      exact mul_div_mul_right _ _ (by exact_mod_cast b.mult_pos.ne')
    exact he.le.trans ((point_le_peak F hx).trans (le_max_left _ _))
  · exact ((div_le_iff₀ (real_card_pos (b.uc_rows hF))).mpr (b.outside x hx)).trans
      (le_max_right _ _)

/-- For any realizable finite marked trace law, even after specifying all pure
    marked rows, the infimum peak is the maximum of the universal infimum
    and the largest marked occurrence probability. Unused marks are allowed. -/
theorem realizable_trace_inf (U : Finset ℕ) (F : Family) (hF : UC F) :
    sInf (traceValues U F) = max (sInf allValues) (peak F U) := by
  have ha : allValues.Nonempty := ⟨_,F,hF,rfl⟩
  have ht : (traceValues U F).Nonempty := ⟨_,F,hF,fun _ => rfl,fun _ _ => Iff.rfl,rfl⟩
  have ba : BddBelow allValues := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G,_,rfl⟩
    exact peak_nonneg G _
  have bt : BddBelow (traceValues U F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G,_,_,_,rfl⟩
    exact peak_nonneg G _
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨t,hmax,hbelow⟩ := exists_between hlt
    obtain ⟨_,⟨H,hH,rfl⟩,hHt⟩ :=
      exists_lt_of_csInf_lt ha ((le_max_left _ _).trans_lt hmax)
    obtain ⟨b⟩ := equal_fibre_lift U F H hF hH (t-globalPeak H) (sub_pos.mpr hHt)
    have hb : globalPeak b.rows ∈ traceValues U F :=
      ⟨b.rows,b.uc_rows hF,fun P => b.trace_probability P,b.pure,rfl⟩
    have hcap : globalPeak b.rows ≤ t :=
      (lift_peak b hF).trans (max_le ((le_max_right _ _).trans_lt hmax).le (by linarith))
    exact (not_le.mpr hbelow) ((csInf_le bt hb).trans hcap)
  · apply le_csInf ht
    rintro _ ⟨G,hG,hlaw,_,rfl⟩
    refine max_le (csInf_le ba ⟨G,hG,rfl⟩) ?_
    apply peak_le_of_points F U (peak_nonneg G _)
    intro x hx
    have he := hlaw (fun A => x ∈ A)
    rw [point_event G hx,point_event F hx] at he
    exact he.ge.trans ((div_le_iff₀ (real_card_pos hG)).mpr (Zeta.Sparse.template_occ G hG x))

#print axioms realizable_trace_inf
end
end Zeta.Configuration
