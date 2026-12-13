import Encoding
import Growth

/-! Finite and asymptotic bounds for the number of distinct independence polynomials. -/

namespace IP
open Asymptotics Filter

theorem ip_graph_injective {a c : ℕ} (r : ℕ) (hr : a ≤ r + 1) :
    Function.Injective (fun W : Fin a → Fin c → Bool => ip (graph r W)) := by
  intro W W' h
  change ip (graph r W) = ip (graph r W') at h
  rw [ip_graph r W hr, ip_graph r W' hr] at h
  exact code_injective (add_left_cancel h)

theorem D_pos (n : ℕ) : 1 ≤ D n := by
  let _ := (finite_polynomials n).fintype
  unfold D
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨_, ⊥, rfl⟩⟩

/-- An a by c binary matrix fits on any n with 2a + 3c ≤ n + 3. -/
theorem D_lower_general (n a c : ℕ) (h : 2 * a + 3 * c ≤ n + 3) : 2 ^ (a * c) ≤ D n := by
  by_cases ha : a = 0
  · simpa [ha] using D_pos n
  by_cases hc : c = 0
  · simpa [hc] using D_pos n
  let r := n + 2 - a - 3 * c
  have hr : a ≤ r + 1 := by unfold r; omega
  have hv : Fintype.card (Vert a c r) = n := by
    simp [Vert, Core, card_stack]
    unfold r
    omega
  exact D_lower_of_family hv (graph (a := a) (c := c) r) (ip_graph_injective r hr)

theorem D_lower (n : ℕ) : 2 ^ ((n / 4) * (n / 6)) ≤ D n :=
  D_lower_general n (n / 4) (n / 6) (by omega)

theorem finite_bounds (n : ℕ) :
    2 ^ (((n + 3) / 4) * ((n + 3) / 6)) ≤ D n ∧ D n ≤ 2 ^ (n.choose 2) :=
  ⟨D_lower_general n _ _ (by omega), D_upper_choose n⟩

/-- In particular the exponent is at least (n-2)^2 / 24 for n ≥ 2. -/
theorem lower_exponent (n : ℕ) : (n - 2) ^ 2 ≤ 24 * (((n + 3) / 4) * ((n + 3) / 6)) := by
  calc
    _ = (n - 2) * (n - 2) := pow_two _
    _ ≤ (4 * ((n + 3) / 4)) * (6 * ((n + 3) / 6)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- The logarithm of the number of distinct polynomials has quadratic growth. -/
theorem log_D_theta :
    (fun n : ℕ => Real.log (D n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
  theta_of_bounds D_lower

end IP
