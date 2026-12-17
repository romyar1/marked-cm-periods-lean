import ColmezArithmetic.SeparationHostRatios
import ColmezArithmetic.SeparationWeilReduction
import ColmezArithmetic.HostTheorem

/-! The constant value and sign at each mark for compatible periods. -/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
namespace CompatibleRatios
variable {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod} (h : CompatibleRatios ω P)
    (models : CompatibleModels) (pos : ComponentPositive ω)
    {K E : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsCMField E]
include h models

theorem unit (j : K →ₐ[ℚ] Qbar) :
    discrepancy (periodOn P j) (artinZ K 0) 1 = 0 := by
  obtain ⟨S⟩ := (conjugation K).type_exists
  let T := (typeEquiv K (ω.comp j)).symm S
  obtain ⟨A,_,ha⟩ := models K K (ω.comp j) T (AlgHom.id ℚ K)
  change artinZ K 0 1 - P 1 = 0
  rw [artinZ_trivial,trivial_log_derivative,h.normalized A ha,sub_self]

include pos

theorem signs (j : K →ₐ[ℚ] Qbar) :
    OneSign (conjugation K) (discrepancy (periodOn P j) (artinZ K 0)) := by
  intro U hu
  obtain ⟨T,rfl⟩ := (typeEquiv K (ω.comp j)).surjective U
  have ht := (typeEquiv_mem_one K (ω.comp j) T).mp hu
  change 0 ≤ discrepancy _ _ (markedAt (ω.comp j) T)
  rw [markedAt_split]
  exact h.mark_nonnegative models pos j T (AlgHom.id ℚ K) ht

end CompatibleRatios
end Colmez
