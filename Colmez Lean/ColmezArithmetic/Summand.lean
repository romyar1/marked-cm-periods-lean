import ColmezArithmetic.SummandExponential
import ColmezArithmetic.SummandProjective

/-!
# A projective CM summand with the specified smaller periods
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {m n : ℕ}
    {A X : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme X]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) X]
    {e : Fin m → E →ₐ[ℚ] L} {r : Fin n → Fin m} {σ : L →+* ℂ}
    {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    (U : CMExponential A (e ∘ r) σ Λ)
    (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (g : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))

set_option maxHeartbeats 1100000 in
theorem summand [IsFullRankLattice Δ]
    (hgf : g.comp f = LinearMap.id)
    (hf : ∀ z ∈ Δ, f z ∈ Λ) (hg : ∀ z ∈ Λ, g z ∈ Δ)
    (hmul : ∀ (d : Fin m → ℂ) z, f (d * z) = (d ∘ r) * f z)
    (ι : X ⟶ A) (ρ : A ⟶ X) [IsLinear (R := 𝓞 E) ι] [IsLinear (R := 𝓞 E) ρ]
    (hi : ι ≫ ρ = 𝟙 X) (hε : ∀ z, U.u z ≫ (ρ ≫ ι) = U.u (f (g z)))
    (hA : Projective (fibre σ A)) :
    ∃ V : CMExponential X e σ Δ, (∀ z, V.u z = U.u (f z) ≫ ρ) ∧ Projective (fibre σ X) := by
  obtain ⟨V,hV,_⟩ := U.summand_exponential f g hgf hf hg hmul ι ρ hi hε
  exact ⟨V,hV,hA.summand ι ρ hi⟩

end Colmez.CMExponential
