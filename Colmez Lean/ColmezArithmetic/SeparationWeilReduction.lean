import ColmezArithmetic.SeparationWeilCompleted
import ColmezArithmetic.HeightExistence

/-!
# Completed reduction for every CM field with Weil data
-/
noncomputable section
namespace Colmez

theorem completedReduction : CompletedReduction :=
  fun _ _ _ _ => completeCriterion

end Colmez
