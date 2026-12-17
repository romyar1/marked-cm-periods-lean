import ColmezArithmetic.SeparationExpansionFrame
import ColmezArithmetic.SeparationExpansionRay

/-!
# Formal origin rays on a power model

The change of base of group schemes carries the complex
uniformization to points above the specified number-field embedding.
Consequently the Taylor arcs in the algebraic model are formal rays
intertwining doubling.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap

variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E]
    {X : PullbackModel E N D.Sections D.J} (b : D.FibreMap X)

lemma base_map : X.arc.genericPt ≫ b.base = specMap b.embedding := by
  rw [ValuativeArc.genericPt_eq,embedding]
  change specMap (algebraMap X.O ℂ) ≫ b.base =
    Spec.map (Spec.preimage b.base ≫ ofHom (algebraMap X.O ℂ))
  rw [Spec.map_comp,Spec.map_preimage]

lemma point_base (z : TorusSpace E) : b.point z ≫ D.A.hom = specMap b.embedding := by
  rw [← b.base_map]
  exact Over.w (b.change.pointEquiv (toUnit (Over.mk X.arc.genericPt) ≫ X.u.expMap z))

lemma point_zero :
    b.point 0 = specMap b.embedding ≫ (0 : D.Points).left := by
  rw [← b.base_map,Category.assoc,← b.change.pullSection_comp,map_zero]
  simp only [point,atGeneric,map_zero,Over.comp_left,Category.assoc]
  rfl

lemma point_twice (z : TorusSpace E) :
    b.point (2 • z) = b.point z ≫ (2 • 𝟙 D.A).left := by
  let h := b.change.pointEquiv (toUnit (Over.mk X.arc.genericPt) ≫ X.u.expMap z)
  have he : b.point (2 • z) = (2 • h).left := by
    change (b.change.pointEquiv
      (toUnit (Over.mk X.arc.genericPt) ≫ X.u.expMap (2 • z))).left = _
    rw [map_nsmul,AddMonObj.comp_nsmul,map_nsmul]
  rw [he,← Category.comp_id h,← AddMonObj.comp_nsmul]
  rfl

variable {I : Type} (e : InfinitePlace E ≃ I) (s : I → ℂ)

def ray (v : I → ℂ) (z : ℂ) : Spec (of ℂ) ⟶ D.A.left :=
  b.point (scaled e s (z • v))

@[simp] lemma ray_zero (v : I → ℂ) : b.ray e s v 0 = b.point 0 := by
  simp [ray]

lemma ray_holomorphic [Fintype I] (v : I → ℂ) : HolomorphicAt (b.ray e s v) 0 := by
  have h : HolomorphicAt (fun w => b.point (scaled e s w)) 0 :=
    (show HolomorphicAt b.point (scaled e s 0) by simpa using b.holomorphic).comp
      (g := scaled e s) (scaled_analytic e s)
  exact (show HolomorphicAt (fun w => b.point (scaled e s w)) ((0 : ℂ) • v)
    by simpa using h).comp (g := fun z : ℂ => z • v) (by fun_prop)

variable {e s} {v : I → ℂ} {t : Spec (of (PowerSeries ℂ)) ⟶ D.A.left}

lemma ray_base (ht : IsTaylorArc (b.ray e s v) t) :
    t ≫ D.A.hom = specMap PowerSeries.C ≫ specMap b.embedding := by
  have h := ht.comp D.A.hom
  simp only [ray,point_base] at h
  exact h.unique (constant_taylorArc _)

lemma ray_twice (ht : IsTaylorArc (b.ray e s v) t) :
    specMap (PowerSeries.rescale (2 : ℂ)) ≫ t = t ≫ (2 • 𝟙 D.A).left := by
  have he : (fun z => b.ray e s v (2*z)) = fun z => b.ray e s v z ≫ (2 • 𝟙 D.A).left := by
    funext z
    rw [ray,ray,← point_twice]
    congr 1
    ext i
    simp only [scaled,Pi.smul_apply,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    ring
  have hd := ht.rescale 2
  rw [he] at hd
  exact hd.unique (ht.comp _)

end PowerBase.FibreMap
end Colmez.Vacuum
