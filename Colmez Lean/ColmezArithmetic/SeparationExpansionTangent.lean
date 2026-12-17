import ColmezArithmetic.SeparationExpansionOrigin
import Lib.Shimura.WeakNeron.ProperTorsion.ClosedDimension

/-!
# Conjugation of an origin ray from its first derivative

In a single affine open, the centre is the algebraic zero and the
first derivatives give the point modulo the square of the parameter.
The rescaling argument then applies to the actual uniformizations.
The change-of-base calculation adapts Axiom Math, revision c578e9b1,
Apache 2.0, `New/Derivatives/Vacuum/MarkedFormalTangent.lean` 242–300.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

private lemma trunc_first {f g : ℂ → ℂ} (τ : ℂ →+* ℂ) (h₀ : τ (f 0) = g 0)
    (h₁ : τ (deriv f 0) = deriv g 0) :
    FormalRay.trunc 2 ((taylorAtZero f).map τ) = FormalRay.trunc 2 (taylorAtZero g) := by
  rw [← sub_eq_zero,← map_sub,FormalRay.mk_zero]
  intro n hn
  rw [map_sub,sub_eq_zero,PowerSeries.coeff_map,coeff_taylorAtZero,coeff_taylorAtZero]
  interval_cases n
  · simpa using h₀
  · simpa using h₁

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase N} {E E' : Type} [Field E] [Field E'] [CMType E] [CMType E']
    {X : PullbackModel E N D.Sections D.J} {Y : PullbackModel E' N D.Sections D.J}
    (b : D.FibreMap X) (b' : D.FibreMap Y)
    {I : Type} (e : InfinitePlace E ≃ I) (e' : InfinitePlace E' ≃ I)
    (r r' : I → ℂ)

def first (g : PointFn D.A.left) (v : I → ℂ) : ℂ :=
  deriv (fun z => g (of ℂ) (b.ray e r v z)) 0

set_option maxHeartbeats 1100000 in
theorem map_ray (τ : ℂ →+* ℂ) (hτ : b'.embedding = τ.comp b.embedding)
    {U : D.A.left.Opens} (hU : IsAffineOpen U) (h₀ : LandsIn (b.point 0) U)
    (v v' : I → ℂ)
    (h₁ : ∀ a : Γ(D.A.left,U), τ (b.first e r (PointFn.ofSection a) v) =
      b'.first e' r' (PointFn.ofSection a) v')
    {t u : Spec (of (PowerSeries ℂ)) ⟶ D.A.left}
    (ht : IsTaylorArc (b.ray e r v) t) (hu : IsTaylorArc (b'.ray e' r' v') u) :
    specMap (PowerSeries.map τ) ≫ t = u := by
  let F := specMap (PowerSeries.map τ)
  let s := specMap b'.embedding
  let s₀ := specMap b.embedding
  let π := specMap (PowerSeries.C (R := ℂ))
  let scale := specMap (PowerSeries.rescale (2 : ℂ))
  have hbase : specMap τ ≫ s₀ = s := by
    unfold s
    rw [hτ]
    exact (Spec.map_comp _ _).symm
  have hc : F ≫ π = π ≫ specMap τ := by
    rw [show F ≫ π = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x n
    exact congrArg (PowerSeries.coeff n) (PowerSeries.map_C τ x)
  have hd : scale ≫ F = F ≫ scale := by
    rw [show scale ≫ F = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext q n
    simp only [CommRingCat.hom_comp, hom_ofHom, RingHom.comp_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, map_mul, map_pow, map_ofNat]
  have ha : (F ≫ t) ≫ D.A.hom = π ≫ s := by
    rw [Category.assoc, b.ray_base ht]
    change F ≫ π ≫ s₀ = _
    rw [← Category.assoc, hc, Category.assoc, hbase]
  let a : Over.mk (π ≫ s) ⟶ D.A := Over.homMk (F ≫ t) ha
  let d : Over.mk (π ≫ s) ⟶ D.A := Over.homMk u (b'.ray_base hu)
  have double (p : Over.mk (π ≫ s) ⟶ D.A) : p.left ≫ (2 • 𝟙 D.A).left = (p+p).left := by
    change (p ≫ (2 • 𝟙 D.A)).left = _
    rw [AddMonObj.comp_nsmul, Category.comp_id, two_nsmul]
  have hda : scale ≫ a.left = (a+a).left := by
    change scale ≫ F ≫ t = _
    rw [← Category.assoc, hd, Category.assoc, b.ray_twice ht, ← Category.assoc]
    exact double a
  have hdd : scale ≫ d.left = (d+d).left := (b'.ray_twice hu).trans (double d)
  have hsrc : LandsIn (b.ray e r v 0) U := by simpa using h₀
  have centre : specMap τ ≫ b.ray e r v 0 = b'.ray e' r' v' 0 := by
    rw [ray_zero,ray_zero,point_zero,point_zero,← Category.assoc,hbase]
  have hdst : LandsIn (b'.ray e' r' v' 0) U := by rw [← centre]; exact hsrc.comp _
  have htU := (ht U _ (PointFn.isRegularOn_ofSection 0) hsrc).1
  have huU := (hu U _ (PointFn.isRegularOn_ofSection 0) hdst).1
  obtain ⟨g,hg⟩ := WeakNeron.ProperTorsion.exists_dim_of_preconnected D.A.hom
    (b.point 0 (IsLocalRing.closedPoint ℂ))
  apply congrArg CommaMorphism.left
    (FormalRay.eq_of_tangent s hg a d hda hdd hU (htU.comp F) huU ?_)
  apply PointFn.point_eq_of_ofSection_eq hU ((htU.comp F).comp _) (huU.comp _)
  intro f
  have hf := PointFn.isRegularOn_ofSection f
  rw [hf (ofHom (FormalRay.trunc 2)) _ (htU.comp F),hf (ofHom (FormalRay.trunc 2)) _ huU,
    hf (ofHom (PowerSeries.map τ)) _ htU,(ht U _ hf hsrc).2,(hu U _ hf hdst).2]
  refine trunc_first τ ?_ (h₁ f)
  exact (hf (ofHom τ) _ hsrc).symm.trans (congrArg (PointFn.ofSection f _) centre)

end PowerBase.FibreMap
end Colmez.Vacuum
