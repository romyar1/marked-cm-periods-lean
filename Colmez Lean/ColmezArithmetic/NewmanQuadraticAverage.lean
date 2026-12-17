import ColmezArithmetic.NewmanQuadraticDifferent
import ColmezArithmetic.NewmanQuadraticMetric

/-!
# The averaged-height input in the arithmetic period deduction

The mean ranges over embedding types, with denominator 2^[K⁺:ℚ].
Its right side involves the induced quadratic representation and the
quotient of absolute discriminants. The averaged theorem and the
period-height identity for each geometric type are inputs.
-/

noncomputable section
open NumberField SharedLean.CM Module
open scoped Real Classical
namespace Colmez

variable {K : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
local notation "F" => maximalRealSubfield K
local notation "G" => K ≃ₐ[ℚ] K

/-- The Yuan–Zhang metric and the logarithmic discriminant term in the
averaged theorem. -/
def YuanZhangAverage (Z₀ : Functional G) (h : EmbeddingType K → ℝ) : Prop :=
  (((∑ Φ, h Φ) / 2 ^ finrank ℚ F : ℝ) : ℂ) =
    -Z₀ (inducedQuadratic (conjugation K)).character / 2 - quadraticLogDiscr K / 4

/-- Transport a height on embedding types using the specified origin. -/
def heightOnTypes (τ : K →ₐ[ℚ] ℂ) (h : EmbeddingType K → ℝ)
    (S : (conjugation K).CMType) : ℂ :=
  h ((typeEquiv K τ).symm S)

theorem YuanZhangAverage.to_group {Z₀ : Functional G} {h : EmbeddingType K → ℝ}
    (ha : YuanZhangAverage Z₀ h) (τ : K →ₐ[ℚ] ℂ) :
    (∑ S, heightOnTypes τ h S) / (Fintype.card (conjugation K).CMType : ℂ) =
      -Z₀ (quadraticInd (conjugation K)) / 2 - conductor K (quadraticInd (conjugation K)) / 4 := by
  have he : (∑ S, heightOnTypes τ h S) = ∑ Φ, (h Φ : ℂ) :=
    Fintype.sum_equiv (typeEquiv K τ).symm _ _ (fun _ => rfl)
  rw [he, card_galois_types, quadratic_conductor]
  unfold YuanZhangAverage at ha
  rw [inducedQuadratic_character] at ha
  simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat] using ha

/-- A common finite term with the two squared Hermitian norms. -/
structure FaltingsMetrics (g : ℕ) where
  finite : ℝ
  colmezSq : ℝ
  yuanZhangSq : ℝ
  pos : 0 < colmezSq
  ratio : yuanZhangSq = colmezSq * ((2 * π) ^ g)⁻¹

namespace FaltingsMetrics
variable {g : ℕ}

def colmez (A : FaltingsMetrics g) : ℝ := A.finite - Real.log A.colmezSq / 2

def yuanZhang (A : FaltingsMetrics g) : ℝ := A.finite - Real.log A.yuanZhangSq / 2

theorem adjust (A : FaltingsMetrics g) :
    A.yuanZhang - g * Real.log (2 * π) / 2 = A.colmez :=
  colmez_metric_shift g A.pos A.ratio A.finite

end FaltingsMetrics

theorem colmez_on_types (τ : K →ₐ[ℚ] ℂ) (P : Functional G)
    (A : EmbeddingType K → FaltingsMetrics (finrank ℚ F))
    (hcol : ∀ Φ, ((A Φ).colmez : ℂ) =
      -P (total (typeEquiv K τ Φ).val) - conductor K (total (typeEquiv K τ Φ).val) / 2)
    (S : (conjugation K).CMType) :
    heightOnTypes τ (fun Φ => (A Φ).yuanZhang) S - genus G * Real.log (2 * π) / 2 =
      -P (total S.val) - conductor K (total S.val) / 2 := by
  have he := hcol ((typeEquiv K τ).symm S)
  rw [Equiv.apply_symm_apply, ← FaltingsMetrics.adjust] at he
  rw [genus_eq_real_degree]
  simpa only [heightOnTypes, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using he

/-- The analytic and averaged inputs in their number-field form, with
the Colmez period identity expressed in the Colmez metric. -/
theorem period_from_averaged_theorem (τ : K →ₐ[ℚ] ℂ)
    (P : Functional G) (Z : ℂ → Functional G) (H : Heights)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    (hc : InducedComparison τ P (conductor K) H)
    (A : EmbeddingType K → FaltingsMetrics (finrank ℚ F))
    (hcol : ∀ Φ, ((A Φ).colmez : ℂ) =
      -P (total (typeEquiv K τ Φ).val) - conductor K (total (typeEquiv K τ Φ).val) / 2)
    (hyz : YuanZhangAverage (Z 0) (fun Φ => (A Φ).yuanZhang))
    (images : ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∃ L : Overfield τ,
      Nonempty (ImageSequence (L.height H Φ) (rootDiscr L.L)
        ((arithmeticData K).beta (typeEquiv K τ Φ).val (1 : K ≃ₐ[ℚ] K)))) :
    PeriodFormula (conjugation K) P (Z 0) :=
  period_from_arithmetic τ P Z H hp hz artin.toOddArtinInputs hc
    (heightOnTypes τ (fun Φ => (A Φ).yuanZhang))
    (colmez_on_types τ P A hcol) (hyz.to_group τ) images

end Colmez
