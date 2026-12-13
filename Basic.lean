module

public import Mathlib

/-! The ordinary independence polynomial, with a predicate for available vertices. -/

@[expose] public section

namespace IP
open Polynomial
noncomputable section
open scoped Classical

def ind {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Prop) : Polynomial ℕ :=
  ∑ s : Finset V, if (∀ v ∈ s, p v) ∧ G.IsIndepSet (s : Set V) then X ^ s.card else 0

def ip {V : Type} [Fintype V] (G : SimpleGraph V) : Polynomial ℕ :=
  ind G (fun _ => True)

end
end IP
