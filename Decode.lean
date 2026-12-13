import Basic

/-!
The graph construction encodes one Boolean matrix, one row per degree.
The leading coefficient of a row is its binary value, in little-endian order.
-/

namespace IP

open Polynomial
open scoped BigOperators Classical
noncomputable section

def code {a c : ℕ} (W : Fin a → Fin c → Bool) : Polynomial ℕ :=
  ∑ i : Fin a, ∑ j : Fin c,
    if W i j = true then X^2 * (1 + X)^(i.val + (c - 1 - j.val)) * (1 + 2 * X)^j.val else 0

private def bits {c : ℕ} (v : Fin c → Bool) : ℕ :=
  ∑ j : Fin c, if v j = true then (2 : ℕ)^j.val else 0

private lemma bits_head {c : ℕ} (v : Fin (c + 1) → Bool) :
    bits v = (if v 0 = true then 1 else 0) + bits (fun j : Fin c => v j.succ) * 2 := by
  unfold bits
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j.succ = true <;> simp [h, pow_succ]

private lemma bits_injective {c : ℕ} : Function.Injective (bits (c := c)) := by
  induction c with
  | zero =>
    intro u v _
    funext j
    exact Fin.elim0 j
  | succ c ih =>
    intro u v h
    rw [bits_head u, bits_head v] at h
    have e : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at h ⊢ <;> omega
    rw [e] at h
    have tail := ih (Nat.eq_of_mul_eq_mul_right (by decide : 0 < (2 : ℕ)) (Nat.add_left_cancel h))
    funext j
    exact Fin.cases e (fun i => congrFun tail i) j

private lemma linear_data (d : ℕ) (hd : d ≠ 0) :
    (1 + C d * X : Polynomial ℕ) ≠ 0 ∧
    (1 + C d * X : Polynomial ℕ).natDegree = 1 ∧
    (1 + C d * X : Polynomial ℕ).leadingCoeff = d := by
  let p : Polynomial ℕ := 1 + C d * X
  have hc : p.coeff 1 = d := by
    unfold p
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    simp
  have hlow : 1 ≤ p.natDegree := le_natDegree_of_ne_zero (show p.coeff 1 ≠ 0 by rw [hc]; exact hd)
  have hupp : p.natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [p, coeff_X, coeff_one, h0, Ne.symm h1]
  have deg := le_antisymm hupp hlow
  have hn : p ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at deg
    omega
  exact ⟨hn, deg, show p.leadingCoeff = d by rw [leadingCoeff, deg, hc]⟩

private def entry {c : ℕ} (i : ℕ) (j : Fin c) : Polynomial ℕ :=
  X^2 * (1 + X)^(i + (c - 1 - j.val)) * (1 + 2 * X)^j.val

private lemma entry_data {c : ℕ} (i : ℕ) (j : Fin c) :
    (entry i j).natDegree = i + (c - 1) + 2 ∧ (entry i j).leadingCoeff = 2^j.val := by
  have h₁ := linear_data 1 (by decide)
  have h₂ := linear_data 2 (by decide)
  rw [map_one, one_mul] at h₁
  rw [show C (2 : ℕ) = (2 : Polynomial ℕ) by norm_num] at h₂
  unfold entry
  constructor
  · rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h₁.1))
          (pow_ne_zero _ h₂.1),
        natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h₁.1),
        natDegree_X_pow, natDegree_pow, natDegree_pow, h₁.2.1, h₂.2.1]
    simp only [mul_one]
    omega
  · simp only [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X, h₁.2.2, h₂.2.2,
      one_pow, one_mul]

private lemma coeff_sum' {ι : Type} (s : Finset ι) (f : ι → Polynomial ℕ) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj, coeff_add, ih]

private def row {c : ℕ} (i : ℕ) (v : Fin c → Bool) : Polynomial ℕ :=
  ∑ j : Fin c, if v j = true then entry i j else 0

private lemma row_top {c : ℕ} (i : ℕ) (v : Fin c → Bool) :
    (row i v).coeff (i + (c - 1) + 2) = bits v := by
  unfold row bits
  rw [coeff_sum']
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [← (entry_data i j).1, coeff_natDegree, (entry_data i j).2]
  · exact coeff_zero _

private lemma lower_rows {a c : ℕ} (W : Fin a → Fin c → Bool) :
    (code W).coeff (a + (c - 1) + 2) = 0 := by
  change (∑ i : Fin a, row i.val (W i)).coeff (a + (c - 1) + 2) = 0
  rw [coeff_sum']
  apply Finset.sum_eq_zero
  intro i _
  unfold row
  rw [coeff_sum']
  apply Finset.sum_eq_zero
  intro j _
  split
  · apply coeff_eq_zero_of_natDegree_lt
    rw [(entry_data i.val j).1]
    omega
  · exact coeff_zero _

private lemma split_last {a c : ℕ} (W : Fin (a + 1) → Fin c → Bool) :
    code W = code (fun i : Fin a => W i.castSucc) + row a (W (Fin.last a)) := by
  change (∑ i : Fin (a + 1), row i.val (W i)) = _
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Read the last row from the highest coefficient and cancel it, then recurse. -/
theorem code_injective {a c : ℕ} : Function.Injective (code (a := a) (c := c)) := by
  induction a with
  | zero =>
    intro W W' _
    funext i
    exact Fin.elim0 i
  | succ a ih =>
    intro W W' h
    rw [split_last W, split_last W'] at h
    have top := congrArg (fun p : Polynomial ℕ => p.coeff (a + (c - 1) + 2)) h
    simp only [coeff_add, lower_rows, zero_add, row_top] at top
    have last := bits_injective top
    rw [last] at h
    have prev := ih (add_right_cancel h)
    funext i
    exact Fin.lastCases last (fun j => congrFun prev j) i

end
end IP
