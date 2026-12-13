import Blocks
import Decode

/-! Encoding a matrix by the missing edges between two cliques. -/

namespace IP
open Polynomial
noncomputable section
open scoped Classical

/-- r isolated vertices and c disjoint edges, before adding the cliques. -/
abbrev Core (c r : ℕ) := Stack Unit (Stack Bool Empty c) r

def coreGraph (c r : ℕ) : SimpleGraph (Core c r) :=
  stack Unit (stack Bool (⊥ : SimpleGraph Empty) c) r

def rowOK (c r i : ℕ) : Core c r → Prop :=
  mask (fun _ : Unit => False) i (fun _ : Stack Bool Empty c => True) r

def colOK (c r j : ℕ) : Core c r → Prop :=
  mask (fun _ : Unit => True) 0 (mask (fun b : Bool => b = true) j (fun _ : Empty => True) c) r

private theorem empty_val : ind (⊥ : SimpleGraph Empty) (fun _ => True) = 1 := by
  have he : (Finset.univ : Finset (Finset Empty)) = {∅} := by
    ext s
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subsingleton.elim _ _))
  have hi : (⊥ : SimpleGraph Empty).IsIndepSet ((∅ : Finset Empty) : Set Empty) :=
    fun x => Empty.elim x
  rw [ind, he, Finset.sum_singleton, ite_eq_left ⟨by simp, hi⟩]
  simp

/-- Choosing row i and column j leaves i+c-j singletons and j free edges. -/
theorem pair_poly {i j r c : ℕ} (hi : i ≤ r) (hj : j ≤ c) :
    ind (coreGraph c r) (fun v => rowOK c r i v ∧ colOK c r j v) =
      (1 + X)^(i + (c - j)) * (1 + 2 * X)^j := by
  unfold coreGraph rowOK colOK
  rw [mask_and _ _ _ _ _ _ _ (by intros; simp)]
  simp only [true_and]
  rw [ind_mask, ind_mask, min_eq_left hi, min_eq_left hj, empty_val]
  have h₂ : factor (fun _ : Bool => True) = 1 + 2 * X := by
    simp [factor, two_mul]
  rw [h₂, pow_add]
  simp [factor]
  ring

abbrev Vert (a c r : ℕ) := Fin a ⊕ (Fin c ⊕ Core (c - 1) r)

def cols (c r : ℕ) := extend (coreGraph (c - 1) r) (fun j : Fin c => colOK (c - 1) r j.val)

def graph {a c : ℕ} (r : ℕ) (W : Fin a → Fin c → Bool) : SimpleGraph (Vert a c r) :=
  extend (cols c r) (fun i => Sum.elim (fun j => W i j = true) (rowOK (c - 1) r i.val))

/-- Contribution of independent sets missing at least one of the two cliques. -/
def bg (a c r : ℕ) : Polynomial ℕ :=
  ip (cols c r) + ∑ i : Fin a, X * ind (coreGraph (c - 1) r) (rowOK (c - 1) r i.val)

theorem ip_extend {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph B)
    (ok : A → B → Prop) : ip (extend G ok) = ip G + ∑ i : A, X * ind G (ok i) := by
  have h : (fun _ : A ⊕ B => True) = Sum.elim (fun _ : A => True) (fun _ : B => True) := by
    funext x
    cases x <;> rfl
  unfold ip
  rw [h, ind_extend]
  simp

/-- Each Boolean entry affects precisely the term for its own pair. -/
theorem ip_graph {a c : ℕ} (r : ℕ) (W : Fin a → Fin c → Bool) (hr : a ≤ r + 1) :
    ip (graph r W) = bg a c r + code W := by
  rw [graph, ip_extend, bg, code, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold cols
  rw [ind_extend, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : W i j = true
  · rw [ite_eq_left h, ite_eq_left h,
      pair_poly (i := i.val) (j := j.val) (r := r) (c := c - 1) (by omega) (by omega)]
    ring
  · simp [h]

end
end IP
