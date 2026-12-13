import Clique

/-!
A stack of pairwise disjoint cliques, above an arbitrary base graph.
The two uses below are singleton cliques and two-vertex cliques.
-/

namespace IP
open Polynomial
noncomputable section
open scoped Classical

def Stack (A B : Type) : ℕ → Type
  | 0 => B
  | n + 1 => A ⊕ Stack A B n

variable {A B : Type}

instance stackFinite [Fintype A] [Fintype B] : (n : ℕ) → Fintype (Stack A B n)
  | 0 => inferInstanceAs (Fintype B)
  | n + 1 =>
    letI : Fintype (Stack A B n) := stackFinite n
    inferInstanceAs (Fintype (A ⊕ Stack A B n))

theorem card_stack [Fintype A] [Fintype B] (n : ℕ) :
    Fintype.card (Stack A B n) = n * Fintype.card A + Fintype.card B := by
  induction n with
  | zero => change Fintype.card B = _; simp
  | succ n ih =>
    change Fintype.card (A ⊕ Stack A B n) = _
    rw [Fintype.card_sum, ih, Nat.succ_mul]
    omega

def stack (A : Type) (G : SimpleGraph B) : (n : ℕ) → SimpleGraph (Stack A B n)
  | 0 => G
  | n + 1 => extend (stack A G n) (fun _ _ => True)

/-- Precisely the first t cliques are unrestricted. The others allow only d. -/
def mask (d : A → Prop) (t : ℕ) (q : B → Prop) : (n : ℕ) → Stack A B n → Prop
  | 0 => q
  | n + 1 => Sum.elim (fun a => n < t ∨ d a) (mask d t q n)

theorem mask_and (d e : A → Prop) (u v : ℕ) (p q : B → Prop) (n : ℕ)
    (h : ∀ i a, ((i < u ∨ d a) ∧ (i < v ∨ e a)) ↔ (i < u ∨ d a)) :
    (fun x => mask d u p n x ∧ mask e v q n x) =
      mask d u (fun y => p y ∧ q y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    change A ⊕ Stack A B n at x
    cases x with
    | inl a => exact propext (h n a)
    | inr b => exact congrFun ih b

def factor [Fintype A] (d : A → Prop) : Polynomial ℕ :=
  1 + ∑ a : A, if d a then X else 0

theorem ind_free [Fintype A] [Fintype B] (G : SimpleGraph B)
    (p : A → Prop) (q : B → Prop) :
    ind (extend G (fun _ _ => True)) (Sum.elim p q) = factor p * ind G q := by
  rw [ind_extend, factor, add_mul, one_mul, Finset.sum_mul]
  simp [ite_mul]

theorem ind_mask [Fintype A] [Fintype B] (G : SimpleGraph B)
    (d : A → Prop) (t : ℕ) (q : B → Prop) (n : ℕ) :
    ind (stack A G n) (mask d t q n) =
      factor (fun _ : A => True) ^ (min t n) * factor d ^ (n - t) * ind G q := by
  induction n with
  | zero =>
    change ind G q = _
    simp
  | succ n ih =>
    change ind (extend (stack A G n) (fun _ : A => fun _ => True))
      (Sum.elim (fun a => n < t ∨ d a) (mask d t q n)) = _
    rw [ind_free, ih]
    by_cases h : n < t
    · simp only [h, true_or, show min t (n+1) = n+1 by omega,
        show min t n = n by omega, show n-t = 0 by omega,
        show n+1-t = 0 by omega, pow_zero, mul_one, pow_succ]
      ring
    · simp only [h, false_or, show min t (n+1) = t by omega,
        show min t n = t by omega, show n+1-t = (n-t)+1 by omega, pow_succ]
      ring

end
end IP
