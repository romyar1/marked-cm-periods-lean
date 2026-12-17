import ColmezArithmetic.StageBaseLine
import ColmezArithmetic.SeparationIntegralPolarization

/-!
# The principal polarization on the enlarged model

First descend the two pairing identities to the integral scheme. They
then pull back to the larger ring of integers and every complex fibre.
-/
noncomputable section
open New New.Space New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
variable {E : Type} [Field E] [CMType E]
    {K T : Type} [Field K] [NumberField K] [Field T] [NumberField T] [Algebra K T]
    {n : ℕ} {C : HodgeChart K n} {H : IntegralSection C.A}
    [ModuleObj (𝓞 E) C.A] [ModuleObj (𝓞 E) (C.extend T).A]
    (b' : Module.Basis Unit (𝓞 T) ((C.extendLine T H.bundle).H0 (𝓞 T)))

set_option maxHeartbeats 1100000 in
theorem extend_polarized {σ : K →+* ℂ} (h : H.Polarized (B := C) σ E)
    (hc : IsGroupBaseChange (A := C.A) (B := (C.extend T).A) (R := 𝓞 E)
      (intBase K T) (C.projection T)) (σ' : T →+* ℂ) :
    (ofBasis (C.extendLine T H.bundle) b').Polarized (B := C.extend T) σ' E := by
  obtain ⟨hp,ha⟩ := H.polarized_integral (B := C) σ h
  let q := isGroupBaseChange_counit (O := 𝓞 E) (A := (C.extend T).A) (specMap (complexMap σ'))
  have eq : (C.extendLine T H.bundle).picClass = H.bundle.picClass.pull (C.projection T).left :=
    (Pic.pull_picClass _ _).symm
  have hs : (C.extendLine T H.bundle).picClass.ParallelogramLaw := by
    rw [eq]
    exact Change.symmetric hc hp
  refine ⟨Change.symmetric q hs,fun a U x y => ?_⟩
  refine Change.adjoint q a (star a) (c := (C.extendLine T H.bundle).picClass) ?_ x y
  intro V v w
  rw [eq]
  exact Change.adjoint hc a (star a) (ha a) v w

end Colmez.Vacuum.IntegralSection
