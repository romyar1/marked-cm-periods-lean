import ColmezArithmetic.SeparationWeilDivisionCriterion
import New.Derivatives.Vacuum.PhysicalCMCompletedModel

/-!
# Good reduction of the marked torus and its signed line
-/
noncomputable section
open New New.WeakNeron NumberField
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem divisionCriterion : DivisionCriterion :=
  @ERH.CMReduction.completedModel_of_unramified_division TorsionPolarization.abelianTorsionDegree

theorem completeCriterion : CompleteCriterion E :=
  completeCriterion_of_division divisionCriterion

theorem ProjectiveTorus.integral_model (h : ProjectiveTorus E) : IntegralSignedModel E :=
  h.signed_model.integral completeCriterion

end Colmez
