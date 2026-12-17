import ColmezArithmetic.CanonicalScheme
import ColmezArithmetic.GeometricAverage

/-!
# The stable Faltings height as a function of the CM type

The value is characterized by equality with the Faltings height
of any projective integral model of the given type. In the geometric
existence theorem we also construct such a model for every type.
The normalization in the paper differs from the scheme metric by
one quarter of the absolute degree times log(2π).
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]

theorem IntrinsicHeight.unique {S : EmbeddingType E} {h k : ℝ}
    (hh : IntrinsicHeight S h) (hk : IntrinsicHeight S k) : h = k :=
  ((intrinsicHeight_iff_canonical S h).mp hh).unique ((intrinsicHeight_iff_canonical S k).mp hk)

def typeHeight (S : EmbeddingType E) : ℝ := sInf {h : ℝ | IntrinsicHeight S h}

def stableFaltingsHeight (S : EmbeddingType E) : ℝ :=
  typeHeight S - finrank ℚ E / (4 : ℝ) * Real.log (2 * π)

theorem IntrinsicHeight.typeHeight_eq {S : EmbeddingType E} {h : ℝ}
    (hh : IntrinsicHeight S h) : typeHeight S = h := by
  have he : {k : ℝ | IntrinsicHeight S k} = {h} :=
    Set.ext fun k => ⟨fun hk => IntrinsicHeight.unique hk hh,fun hk => (show k = h from hk).symm ▸ hh⟩
  rw [typeHeight,he,csInf_singleton]

omit [IsCMField K] in
theorem SchemeHeight.typeHeight_eq {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {h : ℝ}
    (hh : SchemeHeight η S h) : typeHeight S = h :=
  hh.intrinsic.typeHeight_eq

variable (K) in
def MeanFormula : Prop :=
  (∑ S : EmbeddingType K, typeHeight S) / 2 ^ finrank ℚ (maximalRealSubfield K) =
    -(1 / 2 : ℝ) * (deriv (quadraticL K) 0 / quadraticL K 0).re -
      (1 / 4 : ℝ) * quadraticLogDiscr K

theorem MeanFormula.geometric (η : K →ₐ[ℚ] ℂ) (hm : MeanFormula K) : GeometricAverage η := by
  intro H hH
  rw [← show typeHeight = H from funext fun S => (hH S).typeHeight_eq]
  exact hm

end Colmez
