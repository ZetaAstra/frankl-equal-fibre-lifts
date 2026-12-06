import ConfigurationReduction

namespace Zeta.Configuration

/-- Two equinumerous classes implementing union of one encoded Boolean coordinate. -/
structure BalancedLayers (α : Type*) [DecidableEq α] (r : ℝ) where
  low : Finset (Finset α)
  high : Finset (Finset α)
  empty_low : ∅ ∈ low
  disjoint : Disjoint low high
  balance : high.card = low.card
  low_union : ∀ A ∈ low, ∀ B ∈ low, A ∪ B ∈ low
  high_union : ∀ A ∈ high, ∀ B ∈ low ∪ high, A ∪ B ∈ high
  low_bound : ∀ x : α, ((low.filter fun A => x ∈ A).card : ℝ) ≤ r * low.card
  high_bound : ∀ x : α, ((high.filter fun A => x ∈ A).card : ℝ) ≤ r * low.card

abbrev BalancedGadget (r : ℝ) := BalancedLayers Nat r

structure BlockLift (U : Finset Nat) (F : Family) (r : ℝ) where
  rows : Family
  decode : Finset Nat → Finset Nat
  mult : Nat
  mult_pos : 0 < mult
  closed : ∀ A ∈ rows, ∀ B ∈ rows, A ∪ B ∈ rows
  into : ∀ A ∈ rows, decode A ∈ F
  union_decode : ∀ A ∈ rows, ∀ B ∈ rows, decode (A ∪ B) = decode A ∪ decode B
  fiber : ∀ A ∈ F, (rows.filter fun B => decode B = A).card = mult
  trace : ∀ A ∈ rows, A ∩ U = decode A ∩ U
  pure : ∀ A ⊆ U, A ∈ rows ↔ A ∈ F
  outside : ∀ x, x ∉ U → ((rows.filter fun A => x ∈ A).card : ℝ) ≤ r * rows.card

end Zeta.Configuration
