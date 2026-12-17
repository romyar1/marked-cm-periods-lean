import ColmezArithmetic.LocalCharacter
import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor

/-!
# The local exponent from the completed character

The integer sum over global lower groups includes the inertia factor.
Transport to the completion and use the local Artin conductor formula
with the global cutoff. This also covers the unramified case.
-/
noncomputable section
open NumberField SharedLean.CM IsDedekindDomain TauCeti.LocalFieldsRamification
open scoped Classical AdicCompletionExtension
namespace Colmez
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsAbelianGalois F K]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (χ : (K ≃ₐ[F] K) →* ℂ)

theorem local_exponent_mul_inertia :
    conductorNumerator χ w.asIdeal =
      artinConductorExponent (v.adicCompletion F) (w.adicCompletion K) (completedLine v w χ) *
      Fintype.card (w.asIdeal.inertia (K ≃ₐ[F] K)) := by
  have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
  have h := artinConductorExponent_mul_card_eq_sum_range (v.adicCompletion F)
    (w.adicCompletion K) (completedLine v w χ) (completed_cutoff v w χ)
  have h0 := lowerGroup_order v w 0
  rw [lowerGroup_zero, Nat.cast_zero] at h0
  rw [conductorNumerator_completed v w χ, ← h, ← h0, Nat.card_eq_fintype_card]

end Colmez
