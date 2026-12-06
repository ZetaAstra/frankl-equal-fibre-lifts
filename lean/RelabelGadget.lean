import GadgetInterface

namespace Zeta.Configuration
noncomputable section

def BalancedLayers.toNat {α : Type*} [DecidableEq α] [Countable α] {r : ℝ}
    (g : BalancedLayers α r) (hr : 0 ≤ r) : BalancedGadget r := by
  classical
  let f := (nonempty_embedding_nat α).some
  let e : Finset α ↪ Finset ℕ := ⟨Finset.map f, Finset.map_injective f⟩
  have bound (L : Finset (Finset α))
      (h : ∀ a : α, ((L.filter fun A => a ∈ A).card : ℝ) ≤ r * g.low.card) (x : ℕ) :
      (((L.map e).filter fun A => x ∈ A).card : ℝ) ≤ r * (g.low.map e).card := by
    rw [Finset.filter_map, Finset.card_map, Finset.card_map]
    by_cases hx : ∃ a, f a = x
    · obtain ⟨a,rfl⟩ := hx
      simpa [e, Function.comp_def] using h a
    · have hno (A : Finset α) : x ∉ e A := by
        intro hA
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hA
        exact hx ⟨a, ha⟩
      simp [Function.comp_def, hno, mul_nonneg hr (Nat.cast_nonneg g.low.card)]
  refine ⟨g.low.map e,g.high.map e,?_,?_,?_,?_,?_,bound _ g.low_bound,bound _ g.high_bound⟩
  · exact Finset.mem_map.mpr ⟨∅,g.empty_low, Finset.map_empty _⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp ha
    exact Finset.disjoint_left.mp g.disjoint hA ((Finset.mem_map' e).mp hb)
  · simpa using g.balance
  · intro A hA B hB
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hB
    exact Finset.mem_map.mpr ⟨a∪b,g.low_union a ha b hb,Finset.map_union _ _⟩
  · intro A hA B hB
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hA
    rw [← Finset.map_union] at hB
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hB
    exact Finset.mem_map.mpr ⟨a∪b,g.high_union a ha b hb,Finset.map_union _ _⟩

#print axioms BalancedLayers.toNat
end
end Zeta.Configuration
