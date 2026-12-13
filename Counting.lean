module

public import Basic

/-! Counting distinct ordinary independence polynomials on a fixed set of labels. -/

@[expose] public section

namespace IP
open Polynomial
noncomputable section
open scoped Classical

/-- The number of polynomials attained on the labels of Fin n. -/
def D (n : ℕ) : ℕ :=
  Nat.card (Set.range (ip (V := Fin n)))

theorem finite_polynomials (n : ℕ) :
    (Set.range (ip (V := Fin n))).Finite :=
  Set.finite_range _

/-- A bijective change of labels preserves every independent set and its size. -/
theorem ip_comap_equiv {U V : Type} [Fintype U] [Fintype V]
    (e : U ≃ V) (G : SimpleGraph V) : ip (G.comap e) = ip G := by
  unfold ip ind
  refine Fintype.sum_equiv e.finsetCongr _ _ ?_
  intro s
  have h : (G.comap e).IsIndepSet (s : Set U) ↔
      G.IsIndepSet (s.map e.toEmbedding : Set V) := by
    constructor
    · intro hi x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (show x ∈ s.map e.toEmbedding from hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (show y ∈ s.map e.toEmbedding from hy)
      exact hi hu hv (fun huv => hxy (congrArg e huv))
    · intro hi x hx y hy hxy
      have hx' : e x ∈ s.map e.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hy' : e y ∈ s.map e.toEmbedding := Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact hi hx' hy' (fun he => hxy (e.injective he))
  simp only [Equiv.finsetCongr_apply, Finset.card_map, h]
  simp

/-- Encode each graph by its subset of the edges of the complete graph. -/
theorem D_upper_choose (n : ℕ) : D n ≤ 2 ^ (n.choose 2) := by
  let _ := (finite_polynomials n).fintype
  let E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let enc : SimpleGraph (Fin n) → ↥(E.powerset) :=
    fun G => ⟨G.edgeFinset, Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)⟩
  have he : Function.Injective enc := by
    intro G H h
    exact SimpleGraph.edgeFinset_inj.mp
      (show G.edgeFinset = H.edgeFinset from congrArg Subtype.val h)
  unfold D
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (SimpleGraph (Fin n)) := Fintype.card_range_le _
    _ ≤ Fintype.card ↥(E.powerset) := Fintype.card_le_of_injective enc he
    _ = 2 ^ (n.choose 2) := by
      rw [Fintype.card_coe, Finset.card_powerset]
      unfold E
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem D_upper (n : ℕ) : D n ≤ 2 ^ (n ^ 2) :=
  (D_upper_choose n).trans (Nat.pow_le_pow_right (by decide) (Nat.choose_le_pow n 2))

/-- A family on any n-element type suffices, provided its polynomials distinguish the inputs. -/
theorem D_lower_of_family {V : Type} [Fintype V] {n a c : ℕ} (hv : Fintype.card V = n)
    (F : (Fin a → Fin c → Bool) → SimpleGraph V)
    (hf : Function.Injective (fun W => ip (F W))) : 2 ^ (a * c) ≤ D n := by
  let _ := (finite_polynomials n).fintype
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hv).symm
  let code : (Fin a → Fin c → Bool) → ↥(Set.range (ip (V := Fin n))) :=
    fun W => ⟨ip (F W), ⟨(F W).comap e, ip_comap_equiv e (F W)⟩⟩
  have hc : Function.Injective code := by
    intro W W' h
    exact hf (congrArg Subtype.val h)
  unfold D
  rw [Nat.card_eq_fintype_card]
  calc
    _ = Fintype.card (Fin a → Fin c → Bool) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Fintype.card_le_of_injective code hc

end
end IP
