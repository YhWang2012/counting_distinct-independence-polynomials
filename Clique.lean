module

public import Basic

/-! Adjoining a clique with prescribed compatibility across the cut. -/

@[expose] public section

namespace IP
open Polynomial
noncomputable section
open scoped Classical

/-- Vertices on the left form a clique. A cross pair is available precisely
when the corresponding compatibility predicate holds. -/
def extend {A B : Type} (G : SimpleGraph B) (ok : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr v => ¬ ok i v
    | .inr v, .inl i => ¬ ok i v
    | .inr v, .inr w => G.Adj v w
  symm := ⟨by
    rintro (i | v) (j | w) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact G.symm.symm v w h⟩
  loopless := ⟨by
    rintro (i | v) h
    · exact h rfl
    · exact G.loopless.irrefl v h⟩

private theorem extend_condition {A B : Type} (G : SimpleGraph B) (ok : A → B → Prop)
    (p : A → Prop) (q : B → Prop) (s : Finset A) (t : Finset B) :
    ((∀ v ∈ s.disjSum t, Sum.elim p q v) ∧
      (extend G ok).IsIndepSet (s.disjSum t : Set (A ⊕ B))) ↔
    (((∀ i ∈ s, p i) ∧ (∀ i ∈ s, ∀ j ∈ s, i = j)) ∧
      (∀ v ∈ t, q v ∧ ∀ i ∈ s, ok i v) ∧ G.IsIndepSet (t : Set B)) := by
  constructor
  · rintro ⟨h, k⟩
    refine ⟨⟨fun i hi => h (.inl i) (Finset.inl_mem_disjSum.mpr hi), ?_⟩, ?_, ?_⟩
    · intro i hi j hj
      by_contra ne
      exact k (Finset.inl_mem_disjSum.mpr hi) (Finset.inl_mem_disjSum.mpr hj)
        (fun he => ne (Sum.inl.inj he)) ne
    · intro v hv
      refine ⟨h (.inr v) (Finset.inr_mem_disjSum.mpr hv), ?_⟩
      intro i hi
      by_contra hn
      exact k (Finset.inl_mem_disjSum.mpr hi) (Finset.inr_mem_disjSum.mpr hv)
        (by simp) hn
    · intro v hv w hw ne
      exact k (Finset.inr_mem_disjSum.mpr hv) (Finset.inr_mem_disjSum.mpr hw)
        (fun he => ne (Sum.inr.inj he))
  · rintro ⟨⟨hp, hs⟩, hq, ht⟩
    constructor
    · rintro (i | v) h
      · exact hp i (Finset.inl_mem_disjSum.mp h)
      · exact (hq v (Finset.inr_mem_disjSum.mp h)).1
    · rintro (i | v) hx (j | w) hy ne adj
      · exact adj (hs i (Finset.inl_mem_disjSum.mp hx) j (Finset.inl_mem_disjSum.mp hy))
      · exact adj ((hq w (Finset.inr_mem_disjSum.mp hy)).2 i (Finset.inl_mem_disjSum.mp hx))
      · exact adj ((hq v (Finset.inr_mem_disjSum.mp hx)).2 j (Finset.inl_mem_disjSum.mp hy))
      · exact ht (Finset.inr_mem_disjSum.mp hx) (Finset.inr_mem_disjSum.mp hy)
          (fun he => ne (congrArg Sum.inr he)) adj

private theorem split_sum {A B : Type} [Fintype A] [Fintype B]
    (f : Finset (A ⊕ B) → Polynomial ℕ) :
    (∑ u, f u) = ∑ s : Finset A, ∑ t : Finset B, f (s.disjSum t) := by
  let e : (Finset A × Finset B) ≃ Finset (A ⊕ B) := Finset.sumEquiv.symm.toEquiv
  exact (Equiv.sum_comp e f).symm.trans (Fintype.sum_prod_type (fun st => f (e st)))

private theorem sum_singletons {A : Type} [Fintype A] (f : Finset A → Polynomial ℕ)
    (hz : ∀ s, ¬ (∀ i ∈ s, ∀ j ∈ s, i = j) → f s = 0) :
    (∑ s, f s) = f ∅ + ∑ i : A, f {i} := by
  let r : Finset (Finset A) := Finset.univ.image (fun i : A => ({i} : Finset A))
  have hc : ∀ s ∈ (Finset.univ : Finset (Finset A)), s ∉ insert ∅ r → f s = 0 := by
    intro s _ hs
    apply hz
    intro h
    apply hs
    by_cases h0 : s = ∅
    · simp [h0]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    refine Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩))
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun e => e.symm ▸ hi, fun hj => h j hj i hi⟩
  rw [← Finset.sum_subset (Finset.subset_univ (insert ∅ r)) hc,
    Finset.sum_insert (by simp [r])]
  congr 1
  exact Finset.sum_image (by intro i _ j _ h; simpa using h)

/-- No independent set can contain two vertices of the new clique. -/
theorem ind_extend {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph B)
    (ok : A → B → Prop) (p : A → Prop) (q : B → Prop) :
    ind (extend G ok) (Sum.elim p q) =
      ind G q + ∑ i : A, if p i then X * ind G (fun v => q v ∧ ok i v) else 0 := by
  unfold ind
  rw [split_sum]
  simp only [extend_condition, Finset.card_disjSum]
  rw [sum_singletons]
  · congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i
      · simp [hi, Finset.mul_sum, mul_ite, pow_add]
      · simp [hi]
  · intro s hs
    simp [hs]

end
end IP
