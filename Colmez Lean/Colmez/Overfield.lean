import Colmez.Comparison
import SharedLean.CM.Galois

/-! Proposition 2.4, including both directions of the arbitrarily-small-error
quantifier over CM overfields. The extension and its lift can depend on both
the type and the tolerance. The period and component identities used in the
reduction are kept explicit. -/

noncomputable section
open NumberField SharedLean.CM
open scoped ComplexOrder Classical
namespace Colmez

variable {K : Type} [Field K] [NumberField K]

/-- A CM overfield together with a chosen lift of a complex embedding. -/
structure Overfield (τ : K →ₐ[ℚ] ℂ) where
  L : Type
  [fieldL : Field L]
  [nfL : NumberField L]
  [cmL : IsCMField L]
  incl : K →ₐ[ℚ] L
  lift : L →ₐ[ℚ] ℂ
  restriction : lift.comp incl = τ

attribute [instance] Overfield.fieldL Overfield.nfL Overfield.cmL

variable {τ : K →ₐ[ℚ] ℂ}

def Overfield.induce (F : Overfield τ) (Φ : EmbeddingType K) : EmbeddingType F.L :=
  ⟨{ρ | ρ.comp F.incl ∈ Φ.val}, fun ρ => Φ.property (ρ.comp F.incl)⟩

theorem Overfield.induce_lift (F : Overfield τ) (Φ : EmbeddingType K) :
    F.lift ∈ (F.induce Φ).val ↔ τ ∈ Φ.val := by
  change F.lift.comp F.incl ∈ Φ.val ↔ _
  rw [F.restriction]

/-- Equality before conjugacy averaging on a common overgroup of embeddings. -/
theorem Overfield.induced_indicator (F : Overfield τ) (Φ : EmbeddingType K)
    (s : ℂ ≃ₐ[ℚ] ℂ) :
    ind (F.induce Φ).val (s.toAlgHom.comp F.lift) =
      ind Φ.val (s.toAlgHom.comp τ) := by
  have h : s.toAlgHom.comp F.lift ∈ (F.induce Φ).val ↔ s.toAlgHom.comp τ ∈ Φ.val := by
    change s.toAlgHom.comp (F.lift.comp F.incl) ∈ Φ.val ↔ _
    rw [F.restriction]
  unfold ind
  exact if_congr h rfl rfl

/-- A family of component heights, with arguments indexed by actual number fields. -/
abbrev Heights := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  EmbeddingType E → (E →ₐ[ℚ] ℂ) → ℝ

def Overfield.height (F : Overfield τ) (H : Heights) (Φ : EmbeddingType K) : ℝ :=
  H F.L (F.induce Φ) F.lift

variable [IsCMField K] (τ : K →ₐ[ℚ] ℂ)

def baseField : Overfield τ where
  L := K
  incl := AlgHom.id ℚ K
  lift := τ
  restriction := rfl

variable [IsGalois ℚ K]

def markedAt (Φ : EmbeddingType K) : (K ≃ₐ[ℚ] K) → ℂ :=
  marked (typeEquiv K τ Φ).val (1 : K ≃ₐ[ℚ] K)

/-- The standing comparison on induced types, using the inflated class
function. There is no error term in this geometric input. -/
def InducedComparison (P μ : Functional (K ≃ₐ[ℚ] K)) (H : Heights) : Prop :=
  ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∀ F : Overfield τ,
    ComponentIdentity P μ (markedAt τ Φ) (F.height H Φ) (rootDiscr F.L)

/-- The lower estimate with arbitrary tolerance on a possibly varying lift. -/
def ApproxLower (Z₁ : Functional (K ≃ₐ[ℚ] K)) (H : Heights) : Prop :=
  ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∀ δ : ℝ, 0 < δ → ∃ F : Overfield τ,
    threshold Z₁ (markedAt τ Φ) (rootDiscr F.L) - δ ≤ 2 * (F.height H Φ : ℂ)

/-- The analogous upper estimate. -/
def ApproxUpper (Z₁ : Functional (K ≃ₐ[ℚ] K)) (H : Heights) : Prop :=
  ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∀ δ : ℝ, 0 < δ → ∃ F : Overfield τ,
    2 * (F.height H Φ : ℂ) ≤ threshold Z₁ (markedAt τ Φ) (rootDiscr F.L) + δ

private theorem nonneg_of_small_errors {z : ℂ}
    (hz : ∀ d : ℝ, 0 < d → -(d : ℂ) ≤ 2 * z) : 0 ≤ z := by
  rw [Complex.nonneg_iff]
  constructor
  · by_contra! h
    have t := (Complex.le_def.mp (hz (-z.re) (by linarith))).1
    simp at t
    linarith
  · have t := (Complex.le_def.mp (hz 1 one_pos)).2
    simp at t
    linarith

theorem period_iff_approx
    (P Z₀ Z₁ μ : Functional (K ≃ₐ[ℚ] K)) (H : Heights)
    (h1 : P 1 = Z₀ 1) (hz : Z₀ 1 = deriv riemannZeta 0 / riemannZeta 0) (hm : μ 1 = 0)
    (hfe : OddFunctionalEquation (conjugation K) Z₀ Z₁ μ)
    (hc : InducedComparison τ P μ H)
    (hav : AverageZero (conjugation K) (discrepancy P Z₀)) :
    (PeriodFormula (conjugation K) P Z₀ ↔ ApproxLower τ Z₁ H) ∧
    (PeriodFormula (conjugation K) P Z₀ ↔ ApproxUpper τ Z₁ H) := by
  let c := conjugation K
  have comp (Φ : EmbeddingType K) (hΦ : τ ∈ Φ.val) (F : Overfield τ) :
      2 * (F.height H Φ : ℂ) = threshold Z₁ (markedAt τ Φ) (rootDiscr F.L) +
        2 * discrepancy P Z₀ (markedAt τ Φ) :=
    comparison c P Z₀ Z₁ μ hz hm hfe _ (av_class _)
      (marked_one _ ((typeEquiv_mem_one K τ Φ).mpr hΦ))
      (c.marked_pair (typeEquiv K τ Φ) 1) (SharedLean.CM.rootDiscr_pos _) (hc Φ hΦ F)
  have zero (h : PeriodFormula c P Z₀) (Φ : EmbeddingType K) (hΦ : τ ∈ Φ.val) :
      discrepancy P Z₀ (markedAt τ Φ) = 0 := by
    have he := h (markedAt τ Φ) (av_class _) ⟨1, c.marked_pair (typeEquiv K τ Φ) 1⟩
    exact sub_eq_zero.mpr he.symm
  constructor
  · constructor
    · intro h Φ hΦ δ hδ
      refine ⟨baseField τ, ?_⟩
      rw [comp Φ hΦ, zero h Φ hΦ, mul_zero, add_zero]
      exact sub_le_self _ (Complex.zero_le_real.mpr hδ.le)
    · intro lower
      apply (period_iff_oneSign c P Z₀ h1 hav).mpr
      intro S hS
      obtain ⟨Φ, rfl⟩ := (typeEquiv K τ).surjective S
      have hΦ := (typeEquiv_mem_one K τ Φ).mp hS
      apply nonneg_of_small_errors
      intro δ hδ
      obtain ⟨F, hF⟩ := lower Φ hΦ δ hδ
      rw [comp Φ hΦ, sub_eq_add_neg, add_le_add_iff_left] at hF
      exact hF
  · constructor
    · intro h Φ hΦ δ hδ
      refine ⟨baseField τ, ?_⟩
      rw [comp Φ hΦ, zero h Φ hΦ, mul_zero, add_zero]
      exact le_add_of_nonneg_right (Complex.zero_le_real.mpr hδ.le)
    · intro upper
      apply (period_iff_oppositeSign c P Z₀ h1 hav).mpr
      intro S hS
      obtain ⟨Φ, rfl⟩ := (typeEquiv K τ).surjective S
      have hΦ := (typeEquiv_mem_one K τ Φ).mp hS
      apply nonneg_of_small_errors
      intro δ hδ
      obtain ⟨F, hF⟩ := upper Φ hΦ δ hδ
      rw [comp Φ hΦ, add_le_add_iff_left] at hF
      rw [LinearMap.neg_apply, mul_neg, neg_le_neg_iff]
      exact hF

end Colmez
