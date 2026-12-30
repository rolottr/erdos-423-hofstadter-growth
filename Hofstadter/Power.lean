import Hofstadter.Growth

open Filter Asymptotics
namespace Erdos423

/-- A power bound from the two-block method, using only the greedy rule. -/
theorem growth_seven_fifths :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
      (fun n => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ)/5)) := by
  intro a ha
  obtain ⟨B,hB⟩ := ha.growth_nat
  refine isBigO_iff.mpr ⟨(B:ℝ) ^ ((1:ℝ)/5),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg B),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    show (1:ℝ)/5 * (↑(5:ℕ):ℝ) = 1 by norm_num,
    show (7:ℝ)/5 * (↑(5:ℕ):ℝ) = ↑(7:ℕ) by norm_num,
    Real.rpow_one, Real.rpow_natCast]
  exact_mod_cast hB n hn

theorem exponent_lt_sqrt_two : (7:ℝ)/5 < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]

end Erdos423
