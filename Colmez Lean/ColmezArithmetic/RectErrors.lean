import ColmezArithmetic.CompatibleInduction
import ColmezArithmetic.MarkedContributions
import ColmezArithmetic.HeightOfType
import ColmezArithmetic.CanonicalProjective

/-!
# Compatible geometric models and the sign of the marked errors

The first chart of any compatible model computes the intrinsic height.
This makes it possible to choose a different model for each type and
to replace a chosen model by any compatible model of the same type.
-/

noncomputable section
open NumberField SharedLean.CM Module New New.Arakelov
open scoped Classical Real
namespace Colmez

def CompatibleModels : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E) (_ : E →ₐ[ℚ] K),
    ∃ A : CMModel η S, A.C.height = typeHeight S ∧ A.Compatible

def ComponentPositive (ω : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] [IsCMField K] (j : K →ₐ[ℚ] Qbar) {S : EmbeddingType E}
    (A : CMModel (ω.comp j) S), A.Compatible → ∀ i : Fin A.n,
    ∃ x : ℝ, 0 ≤ x ∧ A.componentError i = x

namespace CMModel.Compatible
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    {A : CMModel η S}

set_option maxHeartbeats 1600000 in
omit [IsCMField E] in
theorem intrinsic (h : A.Compatible) : IntrinsicHeight S A.C.height := by
  obtain ⟨he,σ,hσ,_⟩ := h
  let e := fun i => A.φ.comp (A.τ i)
  have hn : 0 < A.n := by
    have hh := finrank_pos (R := ℚ) (M := E)
    rw [← A.size] at hh
    omega
  refine ⟨A.L,inferInstance,inferInstance,σ.toRatAlgHom,A.n,e,
    label_comp_injective A.distinct A.φ,?_,?_⟩
  · have ht : σ.toRatAlgHom.comp A.φ = η := AlgHom.ext hσ
    change Set.range (fun i => (σ.toRatAlgHom.comp A.φ).comp (A.τ i)) = _
    rw [ht,← typeLabel_complex_range (A.τ ⟨0,hn⟩) η S]
    change Set.range (η.comp ∘ A.τ) = Set.range (η.comp ∘ typeLabel η S)
    rw [Set.range_comp,Set.range_comp,A.covers,typeLabel_range]
  · let := A.isogeny.action
    refine ⟨A.C.A,A.C.abelian,A.isogeny.action,A.C.V,A.C.z,σ,A.C.sm,?_,
      CMExponential.projective_complex _,rfl⟩
    have eq : A.isogeny.m = (fun a : 𝓞 E => Matrix.diagonal fun i => e i a) := by
      funext a
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        exact A.isogeny.label a i
      rw [he a i j hij,Matrix.diagonal_apply_ne _ hij]
    rw [← eq]
    exact A.isogeny.hC

theorem height_eq (h : A.Compatible) : A.height = stableFaltingsHeight S := by
  rw [height,stableFaltingsHeight,h.intrinsic.typeHeight_eq,← A.size]
  push_cast
  ring

theorem sum_error (h : A.Compatible) (ρ : E →ₐ[ℚ] K) :
    (∑ i, A.componentError i) = (stableFaltingsHeight S : ℂ) - canonicalArtinHeight S := by
  rw [A.sum_componentError ρ,h.height_eq]

end CMModel.Compatible
end Colmez
