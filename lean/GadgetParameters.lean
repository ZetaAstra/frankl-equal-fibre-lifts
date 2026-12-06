import ConfigurationReduction

namespace Zeta.Configuration

theorem choose_parameters {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ s t : ℕ, 0 < t ∧ let M := m ^ s
      M ^ t ≤ (M + 1) ^ t - M ^ t ∧
      ((M + 1 : ℕ) ^ t : ℝ) ≤ (2 + ε / 4) * (M ^ t : ℝ) ∧
      4 ≤ ε * (M : ℝ) := by
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (8 / ε) hm'
  let M := m ^ s
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  have hbig : 8 < ε * (M : ℝ) := by
    have H := (div_lt_iff hε).mp hs
    dsimp [M]; push_cast; linarith
  let y := ((M : ℝ) + 1) / M
  have hy : 1 < y := (lt_div_iff hM).mpr (by linarith)
  obtain ⟨k, hk, hnext⟩ := exists_nat_pow_near (by norm_num : (1:ℝ) ≤ 2) hy
  refine ⟨s, k+1, Nat.succ_pos _, ?_, ?_, by linarith⟩
  · change M ^ (k+1) ≤ (M+1) ^ (k+1) - M ^ (k+1)
    have h := hnext
    dsimp [y] at h
    rw [div_pow] at h
    have hg := (lt_div_iff (pow_pos hM (k+1))).mp h
    have hn : M^(k+1)+M^(k+1) ≤ (M+1)^(k+1) := by
      exact_mod_cast (show (M:ℝ)^(k+1)+(M:ℝ)^(k+1) ≤ ((M:ℝ)+1)^(k+1) by linarith)
    omega
  · have hy' : 2*y ≤ 2+ε/4 := by
      dsimp [y]
      rw [← mul_div_assoc, div_le_iff₀ hM]
      nlinarith
    have h := (mul_le_mul_of_nonneg_right hk (le_of_lt (lt_trans zero_lt_one hy))).trans hy'
    rw [← pow_succ] at h
    dsimp [y] at h
    rw [div_pow] at h
    simpa [M] using (div_le_iff₀ (pow_pos hM (k+1))).mp h

#print axioms choose_parameters
end Zeta.Configuration
