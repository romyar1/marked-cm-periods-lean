/-
The lifting argument uses Axiom Math c578e9b1,
Lib/CM/Colmez/UniformisationPeriodDatum.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.DiagonalPeriods
import Lib.CM.Colmez.UniformisationPeriodDatum

/-!
# The CM exponential of a given geometric uniformization

The marked Cartesian square retains the actual complex points. A
continuous linear identification of the covering spaces determines
the entire kernel and the exponential on every vector.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry NumberField CommRingCat
open scoped Classical
namespace Colmez.CMExponential
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {d : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ}
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    {Q : Over (Spec (of ℂ))} [AddObj Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (complexBase σ)).obj Q ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    {V : Type} [FinComplexSpace V] (u : Uniformisation Q V)
    (F : V ≃L[ℂ] (Fin n → ℂ))

private def realInverse : (Fin n → ℂ) ≃L[ℝ] V where
  toLinearEquiv := F.symm.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := F.symm.continuous
  continuous_invFun := F.continuous

def transportedLattice : Submodule ℤ (Fin n → ℂ) :=
  ZLattice.comap ℝ u.lattice (realInverse F).toLinearMap

instance transportedLattice_full : IsFullRankLattice (transportedLattice u F) := by
  unfold transportedLattice
  exact ⟨⟩

include hp in
set_option maxHeartbeats 1600000 in
theorem of_uniformisation
    (act : ∀ (a : 𝓞 E) z, u.expMap (F.symm ((Matrix.diagonal fun i => σ (d i a)).mulVec (F z))) =
      a • u.expMap z) :
    ∃ U : CMExponential A d σ (transportedLattice u F),
      ∀ z, atGeneric (O := ℂ) u.expMap z ≫ p.left = (U.u (F z)).left := by
  let e := fibrePointEquiv hp
  let v := e.toAddMonoidHom.comp (u.expMap.comp F.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom)
  have hv (z : Fin n → ℂ) : (v z).left = atGeneric (O := ℂ) u.expMap (F.symm z) ≫ p.left := by
    change (fibrePointEquiv hp (u.expMap (F.symm z))).left = _
    rw [fibrePointEquiv_left]
    rfl
  have imm (z : Fin n → ℂ) : IsHolomorphicImmersionAt (fun w => (v w).left) z := by
    let f := F.symm.toContinuousLinearMap
    let g := fun w => atGeneric (O := ℂ) u.expMap w ≫ p.left
    have h : IsHolomorphicImmersionAt g (f z) :=
      u.isHolomorphicImmersionAt_of_isPullback hp.isPullback _
    rw [show (fun w => (v w).left) = fun w => g (f w) from funext hv]
    refine ⟨h.1.comp (f.analyticAt _),fun w hw => F.symm.injective ?_⟩
    rw [map_zero]
    exact h.2 (f w) ((isJet_comp_iff f.hasFDerivAt h.1).mp hw)
  refine ⟨⟨v,?_,e.surjective.comp (u.surjective.comp F.symm.surjective),
    fun w => (imm w).1,imm 0,?_,?_⟩,?_⟩
  · intro z
    change e (u.expMap (F.symm z)) = 0 ↔ F.symm z ∈ u.lattice
    rw [map_eq_zero_iff e e.injective,u.eq_zero_iff]
  · intro W _ γ hγ
    let γ' : W →+ ComplexPoint Q := e.symm.toAddMonoidHom.comp γ
    have hh (w : W) : (γ' w).left ≫ p.left = (γ w).left := by
      rw [← fibrePointEquiv_left hp]
      exact congrArg Over.Hom.left (e.apply_symm_apply (γ w))
    have hol : HolomorphicAt (atGeneric (O := ℂ) γ') 0 := by
      refine HasGermAt.of_complexFibre hp.isPullback (φ := fun w => (γ' w).left)
        (fun _ => by simp) ?_
      rw [show (fun w => (γ' w).left ≫ p.left) = fun w => (γ w).left from funext hh]
      exact hγ
    obtain ⟨G,hG⟩ := u.universal γ' hol
    refine ⟨F.toContinuousLinearMap.comp G,fun w => ?_⟩
    change e (u.expMap (F.symm (F (G w)))) = γ w
    rw [F.symm_apply_apply,hG]
    exact e.apply_symm_apply _
  · intro a z
    obtain ⟨w,rfl⟩ := F.surjective z
    change e (u.expMap (F.symm ((Matrix.diagonal fun i => σ (d i a)).mulVec (F w)))) =
      a • e (u.expMap (F.symm (F w)))
    rw [act,F.symm_apply_apply]
    change (complexUnitIso σ).hom ≫ hp.pointEquiv (a • u.expMap w) =
      a • ((complexUnitIso σ).hom ≫ hp.pointEquiv (u.expMap w))
    rw [hp.pointEquiv.map_smul,ModuleObj.comp_smul]
  · intro z
    change _ = (v (F z)).left
    rw [hv,F.symm_apply_apply]

end Colmez.CMExponential
