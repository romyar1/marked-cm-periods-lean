import ColmezArithmetic.DirectEvaluation
import ColmezArithmetic.RectInduction
import ColmezArithmetic.RectErrors
import ColmezArithmetic.SeparationWeilFamilyCoherence
import ColmezArithmetic.SeparationWeilReduction
import ColmezArithmetic.ReductionTheorem

/-!
# The sign at a compatible marked period

The integral model of each auxiliary family has a polarization descended
from its generic fibre. Transport through that polarization identifies
the designated component with the original one. No average or choice
of a period functional enters the statement.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    (A₀ : CMModel (ω.comp j) S) (hA : A₀.Compatible)

open Scales
include hA in
set_option synthInstance.maxHeartbeats 340000 in
set_option maxHeartbeats 3000000 in
theorem ChosenBottom.transferred_polarizations (a : ChosenBottom S ((ω.comp j).comp τ)) :
    a.TransferredPolarizations A₀ := by
  filter_upwards [marks_count] with x hc s M
  let : WeilData s.L := s.weil.some.data
  obtain ⟨P⟩ := s.preparation_of_completed M hc (completedReduction s.L)
  obtain ⟨F⟩ := P.family M.ρ
  exact ⟨F.D.model,compatible_induction ω M F.D.model A₀ (s.family_compatible M P F) hA,
    s.polarized_of_family M P F (s.family_conjugate M P F)⟩

include hA in
set_option maxHeartbeats 1600000 in
theorem marked_bound [IsCMField K] (i : Fin A₀.n) :
    threshold (artinZ K 1) (marked (splitType (ω.comp j) S) (A₀.τ i)) (rootDiscr E) ≤
      2 * (A₀.C.part A₀.D i : ℂ) := by
  obtain ⟨a⟩ := exists_chosen_bottom S ((ω.comp j).comp (A₀.τ i)) (A₀.mark i)
  exact ChosenBottom.transferred_sign A₀ rfl (ChosenBottom.transferred_polarizations A₀ hA a)

theorem component_positive (ω : Qbar →ₐ[ℚ] ℂ) : ComponentPositive ω := by
  intro E K _ _ _ _ _ _ _ j S A hA i
  exact A.positive_of_threshold i (marked_bound A hA i)

end Colmez
