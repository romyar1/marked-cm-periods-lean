import ColmezArithmetic.SplitPeriods
import ColmezArithmetic.NewmanQuadraticAverage
import Colmez.ScalesColumns

/-!
# From split comparison charts and evaluated windows to the two formulas

For each CM type containing a fixed mark we only need the two comparison
charts for its chosen auxiliary extension. No comparison on all overfields,
prime-sum asymptotic or limiting determinant inequality is assumed.
The geometric, analytic and evaluated-window inputs are explicit below.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Real Classical ComplexOrder
namespace Colmez

variable {K : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]


theorem markedAt_split (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType K) :
    markedAt η Φ = (marked (splitType η Φ) (AlgHom.id ℚ K) : (K ≃ₐ[ℚ] K) → ℂ) :=
  marked_preimage (fun g : (K ≃ₐ[ℚ] K) => g.toAlgHom) (fun (_ _ : (K ≃ₐ[ℚ] K)) => rfl)
    (splitType η Φ) (1 : (K ≃ₐ[ℚ] K))

omit [IsCMField K] [IsGalois ℚ K] in
theorem extend_component {P μ : Functional (K ≃ₐ[ℚ] K)} {a : (K ≃ₐ[ℚ] K) → ℂ}
    {H H' : ℝ} {L : Type} [Field L] [NumberField L]
    (hc : ComponentIdentity P μ a H (rootDiscr K))
    (hs : 2 * H' - 2 * H = Real.log (rootDiscr L / rootDiscr K)) :
    ComponentIdentity P μ a H' (rootDiscr L) := by
  rw [Real.log_div (SharedLean.CM.rootDiscr_pos L).ne'
    (SharedLean.CM.rootDiscr_pos K).ne'] at hs
  have he := congrArg Complex.ofReal hs
  push_cast at he
  unfold ComponentIdentity at hc ⊢
  linear_combination hc + he

/-- The two induced types share the same period functional on a splitting
group. The field and all the evaluated columns may depend on the marked type. -/
structure MarkedSystem (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType K) (P : Functional (K ≃ₐ[ℚ] K)) (H : Heights) where
  base : SplitPeriods η Φ (AlgHom.id ℚ K) P (H K Φ η)
  F : Overfield η
  M : Type
  [fieldM : Field M]
  [nfM : NumberField M]
  [galM : IsGalois ℚ M]
  ι : M →ₐ[ℚ] ℂ
  ρ : F.L →ₐ[ℚ] M
  hρ : ι.comp ρ = F.lift
  period : Functional (M ≃ₐ[ℚ] M)
  lower : SplitPeriods ι Φ (ρ.comp F.incl) period (H K Φ η)
  upper : SplitPeriods ι (F.induce Φ) ρ period (F.height H Φ)
  windows : EvaluatedWindows (F.height H Φ) (rootDiscr F.L)
    ((arithmeticData K).beta (typeEquiv K η Φ).val (1 : (K ≃ₐ[ℚ] K)))

attribute [instance] MarkedSystem.fieldM MarkedSystem.nfM MarkedSystem.galM

section
variable {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType K} {P : Functional (K ≃ₐ[ℚ] K)} {H : Heights}
  (d : MarkedSystem η Φ P H)

theorem MarkedSystem.component (hΦ : η ∈ Φ.val) :
    ComponentIdentity P (conductor K) (markedAt η Φ) (d.F.height H Φ) (rootDiscr d.F.L) := by
  have hc := d.base.component hΦ
  have hs := split_induced_height d.F Φ hΦ d.ι d.ρ d.hρ d.period H d.lower d.upper
  rw [markedAt_split]
  exact extend_component hc hs

include d in
theorem MarkedSystem.nonneg (hΦ : η ∈ Φ.val) {Z : ℂ → Functional (K ≃ₐ[ℚ] K)}
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z) :
    0 ≤ discrepancy P (Z 0) (markedAt η Φ) := by
  have h := artin.toOddArtinInputs
  have hr := SharedLean.CM.rootDiscr_pos d.F.L
  have hc := comparison (conjugation K) P (Z 0) (Z 1) (conductor K) hz (conductor_one K)
    h.functionalEquation (markedAt η Φ) (av_class _)
    (marked_one _ ((typeEquiv_mem_one K η Φ).mpr hΦ))
    ((conjugation K).marked_pair (typeEquiv K η Φ) 1) hr (d.component hΦ)
  have hs := sign_from_newman (h.newman (typeEquiv K η Φ) 1) hr d.windows.imageSequence
  rw [hc] at hs
  change threshold (Z 1) (markedAt η Φ) _ ≤ _ at hs
  rw [le_add_iff_nonneg_right] at hs
  rw [Complex.nonneg_iff] at hs ⊢
  simp only [two_mul, Complex.add_re, Complex.add_im] at hs
  constructor <;> linarith [hs.1, hs.2]

end

/-- Conditional forms of the paper's period theorem and height corollary
for the Galois CM field. Each auxiliary field occurs only at its own mark. -/
theorem period_from_systems (η : K →ₐ[ℚ] ℂ) (P : Functional (K ≃ₐ[ℚ] K))
    (Z : ℂ → Functional (K ≃ₐ[ℚ] K)) (H : Heights)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    (A : EmbeddingType K → FaltingsMetrics (finrank ℚ (maximalRealSubfield K)))
    (hcol : ∀ Φ, ((A Φ).colmez : ℂ) =
      -P (total (typeEquiv K η Φ).val) - conductor K (total (typeEquiv K η Φ).val) / 2)
    (hyz : YuanZhangAverage (Z 0) (fun Φ => (A Φ).yuanZhang))
    (systems : ∀ Φ : EmbeddingType K, η ∈ Φ.val → Nonempty (MarkedSystem η Φ P H)) :
    PeriodFormula (conjugation K) P (Z 0) ∧
    (∀ Φ, ((A Φ).colmez : ℂ) =
      -Z 0 (total (typeEquiv K η Φ).val) - conductor K (total (typeEquiv K η Φ).val) / 2) := by
  have hz' := hz.trans trivial_log_derivative
  have hav := averageZero_of_height (conjugation K) P (Z 0) (conductor K) (conductor_one K)
    (heightOnTypes η (fun Φ => (A Φ).yuanZhang))
    (fun S => by rw [hz']; exact colmez_on_types η P A hcol S) (hyz.to_group η)
  have hper : PeriodFormula (conjugation K) P (Z 0) := by
    apply (period_iff_oneSign (conjugation K) P (Z 0) (hp.trans hz'.symm) hav).mpr
    intro S hS
    obtain ⟨Φ, rfl⟩ := (typeEquiv K η).surjective S
    have hΦ := (typeEquiv_mem_one K η Φ).mp hS
    obtain ⟨d⟩ := systems Φ hΦ
    exact d.nonneg hΦ hz artin
  refine ⟨hper, fun Φ => ?_⟩
  exact height_of_period (conjugation K) _ (typeEquiv K η Φ).property P (Z 0)
    (conductor K) hper _ (hcol Φ)

end Colmez
