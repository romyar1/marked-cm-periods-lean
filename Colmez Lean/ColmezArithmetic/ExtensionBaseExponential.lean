import ColmezArithmetic.StageBaseChart
import ColmezArithmetic.DiagonalPeriods

/-!
# Lifting a prescribed CM exponential

The pullback along a larger number field has the same complex uniformizing
space, periods and CM action at any embedding over the given one.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.CMExponential
variable {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  [Field T] [NumberField T] {n : ℕ} {A : Over (Spec (of (𝓞 L)))}
  [AddObj A] [ModuleObj (𝓞 E) A] {e : Fin n → E →ₐ[ℚ] L}
  {Λ : Submodule ℤ (Fin n → ℂ)} (φ : L →+* T) (σ' : T →+* ℂ)
  (U : CMExponential A e (σ'.comp φ) Λ)

set_option maxHeartbeats 1600000 in
def baseChange :
    letI := φ.toAlgebra
    CMExponential ((Over.pullback (intBase L T)).obj A)
      (fun i => φ.toRatAlgHom.comp (e i)) σ' Λ := by
  let : Algebra L T := φ.toAlgebra
  let p : (Over.map (intBase L T)).obj ((Over.pullback (intBase L T)).obj A) ⟶ A :=
    (Over.mapPullbackAdj (intBase L T)).counit A
  have h := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBase L T)
  have hb := complexBase_comp_intBase (K := L) σ'
  let R := h.pushAddEquiv hb
  let u := R.symm.toAddMonoidHom.comp U.u
  have hp (v : Fin n → ℂ) : (u v).left ≫ p.left = (U.u v).left :=
    congrArg CommaMorphism.left (R.apply_symm_apply (U.u v))
  have hh (v) : HolomorphicAt (fun w => (u w).left) v := by
    apply holomorphicAt_of_comp_left h.isPullback σ' (fun w => u w)
    have eq : (fun w => (u w).left ≫ p.left) = fun w => (U.u w).left := funext hp
    exact eq.symm ▸ U.hol v
  refine { u := u, lattice := U.lattice, ker := fun v => ?_,
           surj := R.symm.surjective.comp U.surj, hol := hh,
           immersion := ⟨hh 0,?_⟩, universal := ?_, action := ?_ }
  · rw [← U.ker v]
    exact R.symm.map_eq_zero_iff
  · intro v hv
    apply U.immersion.2
    apply isFirstOrderConst_iff.mpr
    intro V s hs
    have hin : LandsIn (u 0).left (p.left ⁻¹ᵁ V) := landsIn_preimage.mpr (by rw [hp]; exact hs)
    have he : (fun w => PointFn.ofSection s (of ℂ) (U.u w).left) =
        fun w => PointFn.ofSection (p.left.app V s) (of ℂ) (u w).left := by
      funext w
      rw [← hp]
      exact (ofSection_pull (p := p) s (of ℂ) (u w).left).symm
    rw [he]
    exact isFirstOrderConst_iff.mp hv _ _ hin
  · intro W _ γ hγ
    obtain ⟨F,hF⟩ := U.universal (R.toAddMonoidHom.comp γ) (hγ.comp_hom p.left)
    exact ⟨F,fun v => R.injective ((R.apply_symm_apply _).trans (hF v))⟩
  · intro a v
    apply R.injective
    exact (R.apply_symm_apply _).trans ((U.action a v).trans
      ((congrArg (a • ·) (R.apply_symm_apply (U.u v)).symm).trans (h.push_smul hb a (u v)).symm))

set_option maxHeartbeats 600000 in
theorem baseChange_point (v : Fin n → ℂ) :
    letI := φ.toAlgebra
    ((U.baseChange φ σ').u v).left ≫ ((Over.mapPullbackAdj (intBase L T)).counit A).left =
      (U.u v).left := by
  let : Algebra L T := φ.toAlgebra
  have h := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBase L T)
  let R := h.pushAddEquiv (complexBase_comp_intBase (K := L) σ')
  exact congrArg CommaMorphism.left (R.apply_symm_apply (U.u v))

end Colmez.CMExponential
