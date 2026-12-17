import ColmezArithmetic.RankRallis
import Lib.Adelic.AutomorphicForms.RealConvolution

/-!
# Residue translations on the principal space

The action of each residue matrix is independent of the integral
lift. It is a representation and preserves the Petersson product.
-/

noncomputable section
open New New.Space NumberField
open scoped Classical InnerProductSpace

namespace Colmez.RankChain
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (V : Space E ι ε) (𝔪 : Modulus E) (a : GInf E ε → ℂ)

theorem reduction_fixes (y : principalForms V 𝔪 a) {k : stdLevel E ι}
    (hk : 𝔪.reductionGL k = 1) : V.formRep a k.val y.val = y.val := by
  have hmem : k.val ∈ 𝔪.levelOfSubgroup ⊥ := ⟨k,hk,rfl⟩
  simpa only [MonoidHom.one_apply, one_smul] using mem_levelSpace.mp y.prop ⟨k.val,hmem⟩

theorem reduction_congr (y : principalForms V 𝔪 a) {k l : stdLevel E ι}
    (he : 𝔪.reductionGL k = 𝔪.reductionGL l) :
    V.formRep a k.val y.val = V.formRep a l.val y.val := by
  have h := reduction_fixes V 𝔪 a y (k := k⁻¹ * l) (by simp [he])
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel_left] using (congrArg (V.formRep a k.val) h).symm

theorem reduction_stable (k : stdLevel E ι) (y : V.Form a) (hy : y ∈ principalForms V 𝔪 a) :
    V.formRep a k.val y ∈ principalForms V 𝔪 a := by
  refine mem_levelSpace.mpr fun h ↦ ?_
  obtain ⟨δ,hδ⟩ := h
  obtain ⟨l,hl,rfl⟩ := hδ
  change 𝔪.reductionGL l = 1 at hl
  simp only [MonoidHom.one_apply, one_smul]
  have h := reduction_congr V 𝔪 a ⟨y,hy⟩ (k := l*k) (l := k) (by simp [hl])
  rw [Subgroup.coe_mul, map_mul] at h
  exact h

def principalTranslate (k : stdLevel E ι) : Module.End ℂ (principalForms V 𝔪 a) :=
  (V.formRep a k.val).restrict (reduction_stable V 𝔪 a k)

def principalAction : Representation ℂ (GL ι 𝔪.ResidueRing) (principalForms V 𝔪 a) where
  toFun g := principalTranslate V 𝔪 a (New.Rows.liftMod g)
  map_one' := LinearMap.ext fun y ↦ Subtype.ext
    (reduction_fixes V 𝔪 a y (New.Rows.reductionGL_liftMod 1))
  map_mul' g h := by
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    have he := reduction_congr V 𝔪 a y (k := New.Rows.liftMod (g*h))
      (l := New.Rows.liftMod g * New.Rows.liftMod h) (by simp)
    rw [Subgroup.coe_mul, map_mul] at he
    exact he

theorem principalAction_apply (g : GL ι 𝔪.ResidueRing) (y : principalForms V 𝔪 a) (x : G E ε) :
    (principalAction V 𝔪 a g y).val x = y.val (x * (1,(New.Rows.liftMod g).val)) := rfl

theorem principalAction_lift (k : stdLevel E ι) (y : principalForms V 𝔪 a) :
    (principalAction V 𝔪 a (𝔪.reductionGL k) y).val = V.formRep a k.val y.val :=
  reduction_congr V 𝔪 a y (New.Rows.reductionGL_liftMod _)

theorem principalAction_inner (g : GL ι 𝔪.ResidueRing) (y z : principalForms V 𝔪 a) :
    ⟪principalAction V 𝔪 a g y, principalAction V 𝔪 a g z⟫_ℂ = ⟪y,z⟫_ℂ :=
  V.inner_formRep (New.Rows.liftMod g).val y.val z.val

end Colmez.RankChain
