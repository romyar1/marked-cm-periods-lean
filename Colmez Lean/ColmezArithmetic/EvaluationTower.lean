import ColmezArithmetic.Inflation
import ColmezArithmetic.CMModel
import ColmezArithmetic.NewmanQuadraticAverage
import Colmez.ArchWindow

/-!
# A one-sided estimate from geometric models and evaluated columns

The auxiliary field, its model, and the sequence of class expansions
can depend on the mark. A single functional on the absolute Galois
group is used for the two fields. The prime-sum function lives on the
fixed splitting group of the original CM field.
-/
noncomputable section
open NumberField SharedLean.CM Filter
open scoped Classical ComplexOrder Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E]
  [Field K] [NumberField K] [IsGalois ℚ K]

structure EvaluationTower (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) where
  F : Overfield ((ω.comp j).comp τ)
  M : Type
  [fieldM : Field M]
  [numberM : NumberField M]
  [galoisM : IsGalois ℚ M]
  incl : K →ₐ[ℚ] M
  ι : M →ₐ[ℚ] Qbar
  compatible : ι.comp incl = j
  model : CMModel (ω.comp ι) (F.induce Φ)
  i : Fin model.n
  lifts : (ω.comp ι).comp (model.τ i) = F.lift
  square : (model.τ i).comp F.incl = incl.comp τ
  Q : ℕ
  degree : ℕ
  C : ℝ
  hQ : 0 < Q
  hC : 0 ≤ C
  rows : ∀ᶠ x in atTop, Nonempty (Arch.System (model.C.part model.D i) (rootDiscr F.L)
    ((arithmeticData K).beta (splitType (ω.comp j) Φ) τ) Q degree x C)

attribute [instance] EvaluationTower.fieldM EvaluationTower.numberM EvaluationTower.galoisM

namespace EvaluationTower
variable {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {Φ : EmbeddingType E}
  {τ : E →ₐ[ℚ] K} (d : EvaluationTower ω j Φ τ)
  {P : AbsolutePeriod} {Z : ℂ → Functional (K ≃ₐ[ℚ] K)}

def Line (P : AbsolutePeriod) : Prop :=
  Nonempty (SplitPeriods (ω.comp d.ι) (d.F.induce Φ) (d.model.τ d.i)
    (periodOn P d.ι) (d.model.C.part d.model.D d.i))

theorem component (hτ : (ω.comp j).comp τ ∈ Φ.val) (h : d.Line P) :
    ComponentIdentity (periodOn P j) (conductor K) (marked (splitType (ω.comp j) Φ) τ)
      (d.model.C.part d.model.D d.i) (rootDiscr d.F.L) := by
  have hc := (Classical.choice h).component (d.model.mark d.i)
  have he : (marked (splitType (ω.comp d.ι) (d.F.induce Φ)) (d.model.τ d.i) :
      (d.M ≃ₐ[ℚ] d.M) → ℂ) =
      marked (splitType (ω.comp d.ι) Φ) (d.incl.comp τ) := by
    rw [← d.square]
    exact marked_preimage (fun ρ : d.F.L →ₐ[ℚ] d.M => ρ.comp d.F.incl)
      (fun _ _ => rfl) (splitType (ω.comp d.ι) Φ) (d.model.τ d.i)
  have hi : (ω.comp d.ι).comp d.incl = ω.comp j := congrArg ω.comp d.compatible
  have ht : ((ω.comp d.ι).comp d.incl).comp τ ∈ Φ.val := by rwa [hi]
  unfold ComponentIdentity at hc ⊢
  rw [he, period_inflation, conductor_inflation _ _ _ _ ht, hi, d.compatible] at hc
  exact hc

omit [IsGalois ℚ K] in
theorem realize_mark [IsCMField K] (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (Φ : EmbeddingType E) (τ : E →ₐ[ℚ] K) :
    ∃ T : (conjugation K).CMType, (marked T.val (1 : K ≃ₐ[ℚ] K) : (K ≃ₐ[ℚ] K) → ℂ) =
      marked (splitType (ω.comp j) Φ) τ := by
  have hc : ∀ ρ, (conjugation K).val • ρ ∈ splitType (ω.comp j) Φ ↔
      ρ ∉ splitType (ω.comp j) Φ := by
    intro ρ
    have he : (ω.comp j).comp ((conjugation K).val • ρ) = bar E ((ω.comp j).comp ρ) :=
      AlgHom.ext fun x => IsCMField.complexEmbedding_complexConj K (ω.comp j).toRingHom (ρ x)
    change (ω.comp j).comp ((conjugation K).val • ρ) ∈ Φ.val ↔ (ω.comp j).comp ρ ∉ Φ.val
    rw [he, Φ.property]
  let S := splitType (ω.comp j) Φ
  let T : (conjugation K).CMType := ⟨{g | g • τ ∈ S}, fun g => by
    change ((conjugation K).val * g) • τ ∈ S ↔ g • τ ∉ S
    rw [mul_smul]
    exact hc _⟩
  have hm : (marked T.val (1 : K ≃ₐ[ℚ] K) : (K ≃ₐ[ℚ] K) → ℂ) = marked S τ := by
    have he := marked_preimage (fun g : K ≃ₐ[ℚ] K => g • τ) (fun g h => mul_smul g h τ)
      S (1 : K ≃ₐ[ℚ] K)
    rwa [one_smul] at he
  exact ⟨T, hm⟩

include d in
theorem bound [IsCMField K] (artin : ArithmeticArtinInputs (conjugation K) Z) :
    threshold (Z 1) (marked (splitType (ω.comp j) Φ) τ) (rootDiscr d.F.L) ≤
      2 * (d.model.C.part d.model.D d.i : ℂ) := by
  have hw := Arch.evaluatedWindows d.hQ d.hC d.rows
  have ha := artin.toOddArtinInputs
  obtain ⟨T, hm⟩ := realize_mark ω j Φ τ
  have h := ha.newman T 1
  have hn : NewmanEstimates (arithmeticData K) (splitType (ω.comp j) Φ) τ Z := by
    obtain ⟨h₁, h₂⟩ := h
    rw [hm] at h₁ h₂
    exact ⟨h₁, h₂⟩
  exact sign_from_newman hn (SharedLean.CM.rootDiscr_pos _) hw.imageSequence

variable [IsCMField K]

theorem comparison_at_mark (hτ : (ω.comp j).comp τ ∈ Φ.val)
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    {H D : ℝ} (hd : 0 < D)
    (hc : ComponentIdentity (periodOn P j) (conductor K)
      (marked (splitType (ω.comp j) Φ) τ) H D) :
    2 * (H : ℂ) = threshold (Z 1) (marked (splitType (ω.comp j) Φ) τ) D +
      2 * discrepancy (periodOn P j) (Z 0) (marked (splitType (ω.comp j) Φ) τ) := by
  obtain ⟨T, hm⟩ := realize_mark ω j Φ τ
  have hb := (conjugation K).marked_pair T 1
  rw [hm] at hb
  exact comparison (conjugation K) _ _ _ _ hz (conductor_one K)
    artin.toOddArtinInputs.functionalEquation _ (av_class _) (marked_one (splitType (ω.comp j) Φ) (τ := τ) hτ) hb hd hc

theorem nonneg (hτ : (ω.comp j).comp τ ∈ Φ.val) (h : d.Line P)
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z) :
    0 ≤ discrepancy (periodOn P j) (Z 0) (marked (splitType (ω.comp j) Φ) τ) := by
  have hc := comparison_at_mark hτ hz artin (SharedLean.CM.rootDiscr_pos _) (d.component hτ h)
  have hs := d.bound artin
  rw [hc, le_add_iff_nonneg_right, Complex.nonneg_iff] at hs
  rw [Complex.nonneg_iff]
  simp only [two_mul, Complex.add_re, Complex.add_im] at hs
  constructor <;> linarith [hs.1, hs.2]

/-- The lower bound on the original component, including a nonnormal
CM field, obtained from the estimates over the auxiliary field. -/
theorem sign [IsCMField E] (hτ : (ω.comp j).comp τ ∈ Φ.val) (h : d.Line P)
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z) {H : ℝ}
    (hbase : SplitPeriods (ω.comp j) Φ τ (periodOn P j) H) :
    threshold (Z 1) (marked (splitType (ω.comp j) Φ) τ) (rootDiscr E) ≤ 2 * (H : ℂ) := by
  rw [comparison_at_mark hτ hz artin (SharedLean.CM.rootDiscr_pos _) (hbase.component hτ),
    le_add_iff_nonneg_right, two_mul]
  exact add_nonneg (d.nonneg hτ h hz artin) (d.nonneg hτ h hz artin)

end EvaluationTower
end Colmez
