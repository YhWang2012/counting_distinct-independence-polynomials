module

public import Counting

/-! The finite counting bounds determine the growth of the logarithm. -/

@[expose] public section

namespace IP
open Asymptotics Filter

/-- Rounding both dimensions down loses at most a constant factor for large n. -/
private theorem floor_product_bound (n : ℕ) (hn : 12 ≤ n) :
    n ^ 2 ≤ 96 * ((n / 4) * (n / 6)) := by
  calc
    n ^ 2 = n * n := pow_two _
    _ ≤ 8 * (n / 4) * (12 * (n / 6)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- Taking logarithms converts the two finite exponential bounds into a
quadratic bound in both directions. -/
theorem theta_of_bounds (h : ∀ n : ℕ, 2 ^ ((n / 4) * (n / 6)) ≤ D n) :
    (fun n : ℕ => Real.log (D n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 (n : ℕ) : (1 : ℝ) ≤ (D n : ℝ) := by
    have hD : 0 < D n := lt_of_lt_of_le (by positivity) (h n)
    exact_mod_cast (show 1 ≤ D n from hD)
  constructor
  · refine isBigO_iff.mpr ⟨Real.log 2, ?_⟩
    filter_upwards with n
    rw [Real.norm_of_nonneg (Real.log_nonneg (h1 n)), Real.norm_of_nonneg (sq_nonneg _)]
    have hu : (D n : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by exact_mod_cast D_upper n
    have hu' := Real.log_le_log (lt_of_lt_of_le zero_lt_one (h1 n)) hu
    rw [Real.log_pow, Nat.cast_pow, mul_comm] at hu'
    exact hu'
  · refine isBigO_iff.mpr ⟨96 / Real.log 2, ?_⟩
    filter_upwards [eventually_ge_atTop (12 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.log_nonneg (h1 n)),
      div_mul_eq_mul_div, le_div_iff₀ hp]
    have hl : (2 : ℝ) ^ ((n / 4) * (n / 6)) ≤ (D n : ℝ) := by exact_mod_cast h n
    have hl' := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at hl'
    have hb : (n : ℝ) ^ 2 ≤ 96 * (↑((n / 4) * (n / 6) : ℕ) : ℝ) := by
      exact_mod_cast floor_product_bound n hn
    calc
      _ ≤ (96 * (↑((n / 4) * (n / 6) : ℕ) : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hb hp.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl' (by norm_num)

end IP
