import ColmezArithmetic.DirectTower
import ColmezArithmetic.TransferHeight
import ColmezArithmetic.DirectComparison

/-! # Evaluation and the sign theorem from component transport -/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix Module Filter
open scoped Classical Matrix ComplexOrder
namespace Colmez.ChosenBottom
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

variable (A₀ : CMModel (ω.comp j) S)

set_option maxHeartbeats 1600000 in
theorem transferred_windows {i : Fin A₀.n} (hi : A₀.τ i = τ)
    (h : a.TransferredImages A₀) :
    Nonempty (EvaluatedWindows (A₀.C.part A₀.D i) (rootDiscr E)
      ((arithmeticData K).beta (splitType (ω.comp j) S) τ)) := by
  let D₀ := a.imageBudget a.charges
  have hd : 150 ≤ D₀.n := le_rfl
  have hC : 1800 ≤ D₀.C := le_max_left _ _
  have hwin := Scales.splitWindow (New.galoisClosureC a.F)
  refine ⟨⟨a.Q,D₀.n,D₀.C,a.Q_pos,by linarith [D₀.minimum],?_⟩⟩
  filter_upwards [h,Stage.eventually_localRange a.Q,Stage.eventually_half a,
    Stage.smallDiagram D₀ hd,Stage.source_bound D₀ hC,Stage.primitiveSmallOfHeight A₀ D₀,
    Stage.smallEdges A₀ D₀ (by omega),eventually_ge_atTop 8,a.stages_with_levels hwin,D₀.regular]
    with x h₀ hr hf hdiag hs hsmall hedge hx hstage hreg
  obtain ⟨s,_,⟨l⟩⟩ := hstage
  obtain ⟨M⟩ := exists_marked_splitting ω j τ s.field
  obtain ⟨d,B,g,hB,⟨w⟩⟩ := h₀ hx hr.count s l M
  have he := hedge s hx l M B g _ (hsmall s M B w.vacuum hB.per_dimension w.mean)
  obtain ⟨v⟩ := s.columns_of_images hx l d (s.branch hx l hr.count) M B g A₀ D₀ w
    (s.branch_bound hx l hr.count d) hr (hf s l) (hdiag s hx l) (hs s) he
  exact ⟨(s.system_of_transfer hx l M B g A₀ D₀ hi hB hreg v).evaluatedWindow⟩

set_option maxHeartbeats 1300000 in
theorem transferred_sign [IsCMField K] {i : Fin A₀.n} (hi : A₀.τ i = τ)
    (h : a.TransferredPolarizations A₀) :
    threshold (artinZ K 1) (marked (splitType (ω.comp j) S) τ) (rootDiscr E) ≤
      2 * (A₀.C.part A₀.D i : ℂ) := by
  obtain ⟨w⟩ := transferred_windows A₀ hi (transferred_images A₀ h)
  obtain ⟨T,he⟩ := EvaluationTower.realize_mark ω j S τ
  obtain ⟨hf,hu⟩ := (cm_lineTheory K).newman T 1
  rw [he] at hf hu
  exact sign_from_newman (Z := artinZ K) ⟨hf,hu⟩ (SharedLean.CM.rootDiscr_pos E) w.imageSequence

end Colmez.ChosenBottom
