import SharedLean.CM.TracePeriods

/-!
# Trace over a fibre of the CM type

All extensions of a chosen embedding belong to the chosen half of the
large type. Their sum, with no conjugate or multiplicity, computes the
relative trace at that embedding.
-/
noncomputable section
open NumberField SharedLean.CM Finset Module
open scoped Classical
namespace Colmez.TraceColumn
variable {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B] [Algebra E B]
    {m n : ℕ} (τ : Fin n → B →ₐ[ℚ] ℂ) (σ : Fin m → E →ₐ[ℚ] ℂ) (r : Fin n → Fin m)
    (hτ : Function.Bijective (pairedEmbeddings τ)) (hσ : Function.Bijective (pairedEmbeddings σ))
    (hres : ∀ i x, τ i (algebraMap E B x) = σ (r i) x)

omit [Algebra E B] in
theorem size_of_paired (hτ : Function.Bijective (pairedEmbeddings τ)) :
    2 * Fintype.card (Fin n) = finrank ℚ B := by
  have h := Fintype.card_congr (Equiv.ofBijective _ hτ)
  rwa [Fintype.card_sum,AlgHom.card,← two_mul] at h

include hτ hσ hres in
theorem fibre_trace (j : Fin m) :
    (∃ i, r i = j) ∧ ∀ x : B,
      (∑ i ∈ univ.filter (fun i => r i = j), τ i x) = σ j (Algebra.trace E B x) := by
  let _ := (σ j).toAlgebra
  let F := {i : Fin n // r i = j}
  let f : F → (B →ₐ[E] ℂ) := fun i =>
    { toRingHom := (τ i.val).toRingHom
      commutes' := fun x => (hres i.val x).trans (congrArg (fun k => σ k x) i.prop) }
  have hf : Function.Bijective f := by
    constructor
    · intro i k he
      have h : pairedEmbeddings τ (.inl i.val) = pairedEmbeddings τ (.inl k.val) :=
        AlgHom.ext fun x => AlgHom.congr_fun he x
      exact Subtype.ext (Sum.inl.inj (hτ.injective h))
    · intro θ
      obtain ⟨i|i,hi⟩ := hτ.surjective θ.toRingHom.toRatAlgHom
      · have hj : pairedEmbeddings σ (.inl (r i)) = pairedEmbeddings σ (.inl j) := by
          apply AlgHom.ext
          intro x
          exact (hres i x).symm.trans
            ((AlgHom.congr_fun hi (algebraMap E B x)).trans (θ.commutes x))
        exact ⟨⟨i,Sum.inl.inj (hσ.injective hj)⟩,AlgHom.ext fun x => AlgHom.congr_fun hi x⟩
      · have hj : pairedEmbeddings σ (.inr (r i)) = pairedEmbeddings σ (.inl j) := by
          apply AlgHom.ext
          intro x
          exact (congrArg (starRingEnd ℂ) (hres i x).symm).trans
            ((AlgHom.congr_fun hi (algebraMap E B x)).trans (θ.commutes x))
        exact False.elim (Sum.inr_ne_inl (hσ.injective hj))
  obtain ⟨i,_⟩ := hf.surjective (IsAlgClosed.lift : B →ₐ[E] ℂ)
  refine ⟨⟨i.val,i.prop⟩,fun x => ?_⟩
  change _ = algebraMap E ℂ (Algebra.trace E B x)
  rw [trace_eq_sum_embeddings ℂ,← Equiv.sum_comp (Equiv.ofBijective f hf)
    (fun θ : B →ₐ[E] ℂ => θ x)]
  exact sum_subtype _ (by simp) (fun i => τ i x)

end Colmez.TraceColumn
