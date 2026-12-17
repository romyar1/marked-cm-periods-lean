import ColmezArithmetic.StagePolarizedModel
import ColmezArithmetic.CanonicalRegular
import ColmezArithmetic.SeparationLevels
import ColmezArithmetic.LineTheorem

/-!
# The lower bound at an individual mark

This step is independent of the averaged height theorem. Both the
geometric construction and the determinant estimates take place
over auxiliary fields, even when the original field is not normal.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Real Classical ComplexOrder
namespace Colmez.ChosenBottom
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod}

set_option maxHeartbeats 1300000 in
theorem sign_of_polarized (A : CMModel (ω.comp j) S) (hA : A.Eigenchart)
    {i : Fin A.n} (hi : A.τ i = τ) (hp : PeriodRatios ω P)
    (hm : PolarizedModels (ω := ω) (j := j) (τ := τ) a) :
    threshold (artinZ K 1) (marked (splitType (ω.comp j) S) τ) (rootDiscr E) ≤
      2 * (A.C.part A.D i : ℂ) := by
  have ha := hp.symbols A hA
  have hr := rigid_of_polarized (ω := ω) (j := j) (τ := τ) hm
  have hj := jets_of_rigid (ω := ω) (j := j) (τ := τ) hr
  have ht := integers_of_jets (ω := ω) (j := j) (τ := τ) hj
  have hg := geometries_of_integers (ω := ω) (j := j) (τ := τ) hp ht
  have hl := lifts_of_geometry A hg
  have hv := evaluation_of_images A ha (images_of_kernels A (kernels_of_lifts hl))
  obtain ⟨w⟩ := evaluated A hi ha (Scales.splitWindow (New.galoisClosureC a.F)) hv
  obtain ⟨T,he⟩ := EvaluationTower.realize_mark ω j S τ
  obtain ⟨hf,hu⟩ := (cm_lineTheory K).newman T 1
  rw [he] at hf hu
  exact sign_from_newman (Z := artinZ K) ⟨hf,hu⟩ (rootDiscr_pos E) w.imageSequence

end Colmez.ChosenBottom
