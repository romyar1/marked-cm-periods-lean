import ColmezArithmetic.RetractHeight
import ColmezArithmetic.SeparationWeilPreparedPoint
import ColmezArithmetic.MarkedStage
import Colmez.ScalesRanks

/-!
# Existence of a dual height by passage to a single auxiliary stage

For an arbitrary split CM type, one of an embedding and its conjugate
is in the type. A single marked cyclotomic stage suffices.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez
open Scales
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {τ : E →ₐ[ℚ] K} {S : EmbeddingType E}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2400000 in
theorem ChosenBottom.Stage.dual_height_of_preparation [WeilData s.L]
    (P : s.WeilPrepared M) :
    ∃ h, DualHeight (ω.comp j) S h :=
  M.dual_height S P.ψ P.U
    (Vacuum.projective_of_groupBaseChange P.fibre.cartesian P.projective) P.dual

variable (ω j S)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1800000 in
theorem exists_dual_of_stage (ρ : E →ₐ[ℚ] K)
    (hu : ∀ τ : E →ₐ[ℚ] K, ∀ a : ChosenBottom S ((ω.comp j).comp τ),
      ∀ x : ℕ, D x * A x = T x → ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field),
        letI := s.weil.some.data
        Nonempty (s.WeilPrepared M)) :
    ∃ h, DualHeight (ω.comp j) S h := by
  have ht : ∃ τ : E →ₐ[ℚ] K, (ω.comp j).comp τ ∈ S.val := by
    by_cases h : ρ ∈ splitType (ω.comp j) S
    · exact ⟨ρ,h⟩
    · exact ⟨dualLabel ρ,by
        change dualLabel ρ ∈ splitType (ω.comp j) S
        exact of_not_not (mt (dualLabel_mem (ω.comp j) S ρ).mp h)⟩
  obtain ⟨t,hm⟩ := ht
  obtain ⟨b⟩ := exists_chosen_bottom S _ hm
  obtain ⟨y,hy⟩ := marks_count.exists
  obtain ⟨d⟩ := b.stage_exists y
  obtain ⟨N⟩ := exists_marked_splitting ω j t d.field
  let := d.weil.some.data
  obtain ⟨P⟩ := hu t b y hy d N
  exact d.dual_height_of_preparation N P

end Colmez
