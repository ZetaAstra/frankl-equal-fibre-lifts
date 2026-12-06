import BlockSubstitution
import LiftConsequences
import SparseGadget

namespace Zeta.Configuration
noncomputable section

/-- The finite construction with equal fibre size. There is no condition on the
    relationship between the template labels and the skeleton labels. -/
theorem equal_fibre_lift (U : Finset ℕ) (F H : Family) (hF : UC F) (hH : UC H)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (BlockLift U F (globalPeak H + ε)) := by
  obtain ⟨g⟩ := Zeta.Sparse.balanced_gadget H hH ε hε
  exact ⟨assemble U F hF.2 (add_nonneg (peak_nonneg H _) hε.le) g⟩

theorem configuration_inf (C : Family) (hC : (support C).Nonempty) :
    sInf (extValues C) = max (sInf allValues) (sInf (locValues C)) := by
  apply configuration_inf_of_lift C hC
  intro F H hF hH ε hε
  obtain ⟨b⟩ := equal_fibre_lift (support C) F H hF.1 hH ε hε
  exact ⟨b.rows,b.admissible_peak hC hF⟩

#print axioms equal_fibre_lift
#print axioms configuration_inf
end
end Zeta.Configuration
