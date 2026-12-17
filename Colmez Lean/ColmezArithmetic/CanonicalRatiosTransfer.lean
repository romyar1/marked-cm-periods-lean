import ColmezArithmetic.CanonicalRatiosLabels
import ColmezArithmetic.SeparationHostRatios

/-!
# Removing the CM condition on the Galois splitting field

Every mark already factors over the CM normal closure. Hence the two
comparison statements, with and without this restriction, are equivalent
for the same absolute period.
-/
noncomputable section
namespace Colmez
variable {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod}

theorem CMCompatibleRatios.compatible (h : CMCompatibleRatios ω P) : CompatibleRatios ω P := by
  intro K _ _ _ E _ _ _ j T B hc b hb i
  exact h.at_model B hc b hb i

theorem CompatibleRatios.cm (h : CompatibleRatios ω P) : CMCompatibleRatios ω P := by
  intro K _ _ _ _ E _ _ _ j T B
  exact h j B

theorem compatibleRatios_iff_cm : CompatibleRatios ω P ↔ CMCompatibleRatios ω P :=
  ⟨CompatibleRatios.cm,CMCompatibleRatios.compatible⟩

end Colmez
