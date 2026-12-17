import ColmezArithmetic.LiftTheorem
import ColmezArithmetic.ThetaEquation

/-!
# The formulas from the odd abelian theta comparison

This version uses no analytic assumptions on higher-dimensional
irreducible Artin functions. The theta data refer only to lines over
the abelian extensions constructed in the induction argument.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Real Classical ComplexOrder
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod} [IsCMField K]

namespace ChosenBottom
variable [IsCMField E] (A : CMModel (ω.comp j) S)

set_option maxHeartbeats 650000 in
theorem nonnegative_of_lines {i : Fin A.n} (hi : A.τ i = τ) (ha : A.Symbols (periodOn P j))
    (hwin : Scales.SplitWindow (New.galoisClosureC a.F)) (h : a.Lifts P)
    (theory : LineTheory K) :
    0 ≤ discrepancy (periodOn P j) (artinZ K 0) (marked (splitType (ω.comp j) S) τ) := by
  have hv := evaluation_of_images A ha (images_of_kernels A (kernels_of_lifts h))
  obtain ⟨w⟩ := evaluated A hi ha hwin hv
  obtain ⟨T, he⟩ := EvaluationTower.realize_mark ω j S τ
  obtain ⟨hr, hu⟩ := theory.newman T 1
  have hb := (conjugation K).marked_pair T 1
  rw [he] at hr hu hb
  have hs := sign_from_newman (Z := artinZ K) ⟨hr, hu⟩ (SharedLean.CM.rootDiscr_pos E) w.imageSequence
  have ht := A.mark i
  have hc := A.component_of_symbol (ha i)
  rw [hi] at ht hc
  have hm := comparison (conjugation K) _ _ _ _ (artinZ_trivial K) (conductor_one K)
    theory.functionalEquation (marked (splitType (ω.comp j) S) τ) (av_class _) (marked_one (splitType (ω.comp j) S) (τ := τ) ht) hb (SharedLean.CM.rootDiscr_pos E) hc
  rw [hm, le_add_iff_nonneg_right, Complex.nonneg_iff] at hs
  rw [Complex.nonneg_iff]
  simp only [two_mul, Complex.add_re, Complex.add_im] at hs
  constructor <;> linarith [hs.1, hs.2]

end ChosenBottom

set_option maxHeartbeats 650000 in
theorem period_and_height_of_lines (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (hp : P 1 = (Real.log (2 * π) : ℂ)) (theory : LineTheory K)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (artinZ K 0) (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ChosenBottom.Lifts (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b P) :
    PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -artinZ K 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  have hz := artinZ_trivial K
  have hav := vanishing_from_models (ω.comp j) (periodOn P j) (artinZ K 0) B
    (fun T => (B T).periods _ (hB T)) hz hyz
  have h1 : periodOn P j 1 = artinZ K 0 1 := hp.trans (hz.trans trivial_log_derivative).symm
  have hper : PeriodFormula (conjugation K) (periodOn P j) (artinZ K 0) := by
    apply (period_iff_oneSign (conjugation K) _ _ h1 hav).mpr
    intro U hu
    obtain ⟨T, rfl⟩ := (typeEquiv K (ω.comp j)).surjective U
    have ht := (typeEquiv_mem_one K (ω.comp j) T).mp hu
    obtain ⟨b⟩ := exists_chosen_bottom T (ω.comp j) ht
    have hi : AlgHom.id ℚ K ∈ Set.range (B T).τ := by rw [(B T).covers]; exact ht
    obtain ⟨i, hi⟩ := hi
    change 0 ≤ discrepancy _ _ (markedAt (ω.comp j) T)
    rw [markedAt_split]
    exact ChosenBottom.nonnegative_of_lines (B T) hi (hB T) (windows T b) (input T ht b) theory
  exact ⟨hper, fun _ _ _ _ _ A h => A.height_of_formula (A.periods _ h) hper⟩

end Colmez
