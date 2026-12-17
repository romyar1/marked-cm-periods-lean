import ColmezArithmetic.LocalExponent
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification

/-!
# The finite conductor of the kernel field

The local character of the decomposition group has the exponent of
the class field theoretic conductor of its fixed field. Consequently
the global ramification sum computes the norm of this particular ideal.
-/
noncomputable section
open NumberField IsDedekindDomain IntermediateField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped Classical AdicCompletionExtension
namespace Colmez
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsAbelianGalois F K]

theorem abelian_hasConductor (χ : (K ≃ₐ[F] K) →* ℂ) :
    HasConductor χ (abelianConductor F (fixedField χ.ker)).finitePart := by
  refine ⟨(abelianConductor F _).finitePart_ne_bot, ?_⟩
  intro v hv hv0 w hw ho
  let V : HeightOneSpectrum (𝓞 F) := ⟨v,hv,hv0⟩
  let W : HeightOneSpectrum (𝓞 K) := ⟨w,hw,Ideal.ne_bot_of_liesOver_of_ne_bot hv0 w⟩
  have : W.asIdeal.LiesOver V.asIdeal := ho
  have he := exponent_abelianConductor_fixedField_ker V W χ
  rw [Modulus.exponent_eq_multiplicity] at he
  exact (local_exponent_mul_inertia V W χ).trans (congrArg
    (fun n => n * Fintype.card (w.inertia (K ≃ₐ[F] K))) he.symm)

end Colmez
