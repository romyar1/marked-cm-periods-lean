import ColmezArithmetic.StageColumns

/-!
# From individual stage inputs to the two formulas

No fixed overfield model is necessary. The scheme, its normal field
of definition, and the column space can all vary with the scale.
We choose the field, the lift of the mark, the common splitting field
and the three levels before invoking the evaluation input.
-/
noncomputable section
open NumberField SharedLean.CM Filter
open scoped Real Classical ComplexOrder
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}
    {P : AbsolutePeriod} {Z : ℂ → Functional (K ≃ₐ[ℚ] K)}

namespace ChosenBottom

/-- Simultaneous geometric and local data at each sufficiently large
scale. This hypothesis contains the remaining evaluation problem. -/
def Evaluation (a : ChosenBottom S ((ω.comp j).comp τ))
    (A : CMModel (ω.comp j) S) (P : AbsolutePeriod) (D : Budget a) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (s : a.Stage x) (l : s.Levels)
    (M : MarkedSplitting ω j τ s.field),
    ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock),
      B.Symbols (periodOn P M.ι) ∧ Nonempty (s.Columns hx l M B g A D)

variable [IsCMField E] (A : CMModel (ω.comp j) S) {D : Budget a}

theorem evaluated {i : Fin A.n} (hi : A.τ i = τ) (ha : A.Symbols (periodOn P j))
    (hwin : Scales.SplitWindow (New.galoisClosureC a.F)) (h : a.Evaluation A P D) :
    Nonempty (EvaluatedWindows (A.C.part A.D i) (rootDiscr E)
      ((arithmeticData K).beta (splitType (ω.comp j) S) τ)) := by
  refine ⟨⟨a.Q, D.n, D.C, a.Q_pos, by linarith [D.minimum], ?_⟩⟩
  filter_upwards [h, eventually_ge_atTop 8, a.stages_with_levels hwin, D.regular]
    with x hh hx hs hr
  obtain ⟨s, _, ⟨l⟩⟩ := hs
  obtain ⟨M⟩ := exists_marked_splitting ω j τ s.field
  obtain ⟨B, g, hb, ⟨v⟩⟩ := hh hx s l M
  exact ⟨(s.system hx l M B g A D hi ha hb hr v).evaluatedWindow⟩

variable [IsCMField K]

/-- Theorem on the sign at a mark of any CM field split by K. -/
theorem sign {i : Fin A.n} (hi : A.τ i = τ) (ha : A.Symbols (periodOn P j))
    (hwin : Scales.SplitWindow (New.galoisClosureC a.F)) (h : a.Evaluation A P D)
    (artin : ArithmeticArtinInputs (conjugation K) Z) :
    threshold (Z 1) (marked (splitType (ω.comp j) S) τ) (rootDiscr E) ≤
      2 * (A.C.part A.D i : ℂ) := by
  obtain ⟨w⟩ := evaluated A hi ha hwin h
  obtain ⟨T, he⟩ := EvaluationTower.realize_mark ω j S τ
  obtain ⟨hr, hu⟩ := artin.toOddArtinInputs.newman T 1
  rw [he] at hr hu
  exact sign_from_newman ⟨hr, hu⟩ (SharedLean.CM.rootDiscr_pos _) w.imageSequence

theorem nonnegative {i : Fin A.n} (hi : A.τ i = τ) (ha : A.Symbols (periodOn P j))
    (hwin : Scales.SplitWindow (New.galoisClosureC a.F)) (h : a.Evaluation A P D)
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z) :
    0 ≤ discrepancy (periodOn P j) (Z 0) (marked (splitType (ω.comp j) S) τ) := by
  have hs := sign A hi ha hwin h artin
  have ht := A.mark i
  have hc := A.component_of_symbol (ha i)
  rw [hi] at ht hc
  have he := EvaluationTower.comparison_at_mark ht hz artin (SharedLean.CM.rootDiscr_pos E) hc
  rw [he, le_add_iff_nonneg_right, Complex.nonneg_iff] at hs
  rw [Complex.nonneg_iff]
  simp only [two_mul, Complex.add_re, Complex.add_im] at hs
  constructor <;> linarith [hs.1, hs.2]

end ChosenBottom

variable [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

/-- A simultaneous reduction with the choices of auxiliary field,
cyclotomic stage, splitting field, marked coordinates and levels all
made in the proof. The height conclusion also covers nonnormal types. -/
theorem period_and_height_of_stages (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (Z : ℂ → Functional G)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (Z 0) (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ∃ D : b.Budget, ChosenBottom.Evaluation (τ := AlgHom.id ℚ K) b (B T) P D) :
    PeriodFormula (conjugation K) (periodOn P j) (Z 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -Z 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  have hav := vanishing_from_models (ω.comp j) (periodOn P j) (Z 0) B
    (fun T => (B T).periods _ (hB T)) hz hyz
  have h1 : periodOn P j 1 = Z 0 1 := hp.trans (hz.trans trivial_log_derivative).symm
  have hper : PeriodFormula (conjugation K) (periodOn P j) (Z 0) := by
    apply (period_iff_oneSign (conjugation K) _ _ h1 hav).mpr
    intro U hu
    obtain ⟨T, rfl⟩ := (typeEquiv K (ω.comp j)).surjective U
    have ht := (typeEquiv_mem_one K (ω.comp j) T).mp hu
    obtain ⟨b⟩ := exists_chosen_bottom T (ω.comp j) ht
    obtain ⟨D, hd⟩ := input T ht b
    have hi : AlgHom.id ℚ K ∈ Set.range (B T).τ := by rw [(B T).covers]; exact ht
    obtain ⟨i, hi⟩ := hi
    change 0 ≤ discrepancy _ _ (markedAt (ω.comp j) T)
    rw [markedAt_split]
    exact ChosenBottom.nonnegative (B T) hi (hB T) (windows T b) hd hz artin
  exact ⟨hper, fun _ _ _ _ _ A h => A.height_of_formula (A.periods _ h) hper⟩

end Colmez
