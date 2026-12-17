import ColmezArithmetic.SeparationModelStage
import Lib.Shimura.WeakNeron.TorsionDegree.FiniteKernel

/-!
# A coefficient field for the first division point

The fourth-division point is taken on the original Hodge chart,
without choosing any theta model over a field. Its kernel algebra
gives a number field. The same point can be used over every larger
coefficient field embedded over that one.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    {H : IntegralSection B.A} {σ : L →+* ℂ} (C : H.Chart σ E)

abbrev firstAddress (E : Type) [Field E] [CMType E] [WeilData E] :=
  halfPoint 1 (divisionGenerator E one_ne_zero)

structure Marker where
  k : Type
  [field : Field k]
  [number : NumberField k]
  κ : L →+* k
  β : k →+* ℂ
  restricts : β.comp κ = σ
  t : Spec (of k) ⟶ B.A.left
  base : t ≫ B.A.hom = specMap κ ≫ genericBase L
  reads : specMap β ≫ t = (C.e (firstAddress E)).left

attribute [local instance] Marker.field Marker.number

set_option maxHeartbeats 1100000 in
theorem exists_marker : Nonempty (C.Marker B) := by
  let A := (Over.pullback (genericBase L)).obj B.A
  let p := (Over.mapPullbackAdj (genericBase L)).counit B.A
  let P := isGroupBaseChange_counit (O := ℤ) (A := B.A) (genericBase L)
  let i : (Over.map (genericBase L)).obj (Over.mk (specMap σ)) ⟶ Over.mk (complexBase σ) :=
    Over.homMk (𝟙 _) (by simp [complexBase,genericBase])
  let x : Over.mk (specMap σ) ⟶ A := P.pointEquiv.symm (i ≫ C.e (firstAddress E))
  have hx : x ≫ ((2*1 : ℕ)^2 • 𝟙 A) = 0 := by
    have h : (2*1 : ℕ)^2 • C.e (firstAddress E) = 0 := by
      rw [← map_nsmul,C.kernel]
      exact generator_torsion one_ne_zero
    rw [AddMonObj.comp_nsmul,Category.comp_id]
    apply P.pointEquiv.injective
    rw [map_nsmul,map_zero,show P.pointEquiv x = i ≫ C.e (firstAddress E) from
      P.pointEquiv.apply_symm_apply _,← AddMonObj.comp_nsmul,h,AddMonObj.comp_zero]
  have hd : SmoothOfRelativeDimension n A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback P.isPullback B.sm
  have hm : (((2 * 1 : ℕ)^2 : ℕ) : L) ≠ 0 := by norm_num
  have hf := WeakNeron.TorsionDegree.isFinite_nsmul hd hm
  obtain ⟨k,hk,hn,f,e,t,he,ht,hy⟩ := descends_kernel _ hf x hx
  refine ⟨⟨k,f,e,he,t ≫ p.left,?_,?_⟩⟩
  · rw [Category.assoc,P.isPullback.w,← Category.assoc,ht]
  · have hp : x.left ≫ p.left = 𝟙 _ ≫ (C.e (firstAddress E)).left :=
      congrArg CommaMorphism.left (P.pointEquiv.apply_symm_apply (i ≫ C.e (firstAddress E)))
    rw [← Category.assoc,hy,hp,Category.id_comp]

def marker : C.Marker B := Classical.choice (C.exists_marker B)

namespace Marker
variable {B C} (M : C.Marker B)

structure Extension where
  k : Type
  [field : Field k]
  [number : NumberField k]
  f : M.k →+* k
  β : k →+* ℂ
  compatible : β.comp f = M.β

attribute [local instance] Extension.field Extension.number

def trivial : M.Extension where
  k := M.k
  f := RingHom.id _
  β := M.β
  compatible := rfl

namespace Extension
variable {M} (R : M.Extension)

abbrev κ := R.f.comp M.κ
abbrev base := specMap R.κ ≫ genericBase L
abbrev point := specMap R.f ≫ M.t

theorem point_base : R.point ≫ B.A.hom = R.base := by
  rw [point,Category.assoc,M.base,← Category.assoc,← Spec.map_comp]
  rfl

theorem reads : specMap R.β ≫ R.point = (C.e (firstAddress E)).left := by
  rw [point,← Category.assoc,← Spec.map_comp]
  change specMap (R.β.comp R.f) ≫ M.t = _
  rw [R.compatible,M.reads]

theorem reads_conjugate {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)} (h : C.MarkedDivision ρ C') :
    specMap ((ρ : ℂ →+* ℂ).comp R.β) ≫ R.point = (C'.e (firstAddress (Fibre E ρ))).left := by
  rw [show specMap ((ρ : ℂ →+* ℂ).comp R.β) =
    specMap (ρ : ℂ →+* ℂ) ≫ specMap R.β from Spec.map_comp (ofHom R.β) (ofHom (ρ : ℂ →+* ℂ)),Category.assoc,R.reads]
  exact (h 1 one_ne_zero).symm

end Extension
end Marker
end Colmez.Vacuum.IntegralSection.Chart
