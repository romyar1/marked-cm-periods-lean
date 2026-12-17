import ColmezArithmetic.SingleHeight
import ColmezArithmetic.QuadraticRay

/-!
# The averaged formula as an equation on actual CM abelian schemes

The average is independent of each choice of number ring, scheme,
and Lie chart. Its analytic side uses the primitive quadratic
Hecke character of the CM extension of the maximal real subfield.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    (η : K →ₐ[ℚ] ℂ)

def GeometricAverage : Prop :=
  ∀ H : EmbeddingType K → ℝ, (∀ S, SchemeHeight η S (H S)) →
    (∑ S, H S) / 2 ^ finrank ℚ (maximalRealSubfield K) =
      -(1 / 2 : ℝ) * (deriv (quadraticL K) 0 / quadraticL K 0).re -
        (1 / 4 : ℝ) * quadraticLogDiscr K

theorem geometricAverage_iff (H : EmbeddingType K → ℝ)
    (hH : ∀ S, SchemeHeight η S (H S)) :
    GeometricAverage η ↔ RealAverage K H := by
  refine ⟨fun h => (realAverage_iff K H).mpr (h H hH),?_⟩
  intro h G hG
  have he : G = H := funext fun S => (hG S).unique (hH S)
  exact (realAverage_iff K G).mp (he.symm ▸ h)

end Colmez
