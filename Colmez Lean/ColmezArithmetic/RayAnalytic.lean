import ColmezArithmetic.RayGamma
import ColmezArithmetic.SeparationRayReciprocity

/-!
# Assembly of the abelian line identity

Separate class field theory from Poisson summation. The analytic
statement depends only on the base field and its narrow ray characters.
The choice of ideal, local values and primitivity belongs to the
reciprocity statement.
-/
noncomputable section
open SharedLean.Artin NumberField Module
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical ComplexConjugate
namespace Colmez.Ray

def GaussianTheory (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (m : Ideal (𝓞 F)), m ≠ ⊥ →
    ∀ ψ : RayClassCharacter F m, ψ.IsPrimitive → ¬ψ.IsPrincipal → OddSigns ψ →
    ∃ (L : ℂ → ℂ) (f : ℝ → ℂ) (ε : ℂ), IdealSeries (asIdeal ψ) L ∧ ‖ε‖ = 1 ∧
      (∀ z : ℂ, 0 < z.re → HasMellin f z (RayParity.κδ F Finset.univ z * L z)) ∧
      ∀ t : ℝ, 0 < t → theta f (lineScale m * t)⁻¹ = ε * conj (theta f t)

def PrimitiveLines (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] : Prop :=
  ∀ χ : (K ≃ₐ[F] K) →* ℂ, TotallyOddLine χ →
    ∃ (m : Ideal (𝓞 F)) (ψ : RayClassCharacter F m),
      HasConductor χ m ∧ ψ.IsPrimitive ∧ ¬ψ.IsPrincipal ∧ HasLocalValues χ ψ ∧ OddSigns ψ

theorem abelian_of_gaussian {F K : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [Algebra F K]
    (ha : GaussianTheory F) (hr : PrimitiveLines F K) : AbelianTheta F K := by
  intro χ hχ
  obtain ⟨m,ψ,hm,hp,hn,hv,ho⟩ := hr χ hχ
  obtain ⟨L,f,ε,hL,hε,hf,he⟩ := ha m hm.1 ψ hp hn ho
  obtain ⟨g,hg,hg'⟩ := scale_gaussian hf he
  exact ⟨m,asIdeal ψ,L,g,ε,hm,hv,hL,hε,hg,hg'⟩

theorem line_theta_of_gaussian {K : Type} [Field K] [NumberField K] [IsCMField K]
    (x : K ≃ₐ[ℚ] K) (ha : GaussianTheory (lineField x))
    (hr : PrimitiveLines (lineField x) K) : AbelianTheta (lineField x) K := by
  have := lineField_real x
  exact abelian_of_gaussian ha hr

end Colmez.Ray
