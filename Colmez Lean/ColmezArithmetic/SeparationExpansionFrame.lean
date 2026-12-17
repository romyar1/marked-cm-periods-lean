import ColmezArithmetic.SeparationVacuumGeometric
import Lib.General.Analysis.HolomorphicIntegrals

/-!
# Reading a section through a local algebraic frame

On an open containing the origin, evaluation of any algebraic
section is the product of its regular coordinate with one common
analytic factor. The factor comes from the chosen line isomorphism
and one nonzero theta coordinate of the valuative model.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase

variable {N : ℕ} {D : PowerBase N} {E : Type} [Field E] [CMType E]
    {X : PullbackModel E N D.Sections D.J} (b : D.FibreMap X)

def FibreMap.point (z : TorusSpace E) : Spec (of ℂ) ⟶ D.A.left :=
  atGeneric X.u.expMap z ≫ b.π.left

theorem FibreMap.holomorphic : HolomorphicAt b.point 0 :=
  (X.u.holomorphicAt 0).comp_hom b.π.left

structure FibreMap.LocalFrame (j : D.I) where
  u : X.I × D.I → PointFn X.A.left
  lift : IsPullbackVia X.L D.L b.π.left X.sectionOf u
  i : X.I
  nonzero : X.θ 0 i ≠ 0
  inside : LandsIn (b.point 0) (D.L.opens j)

theorem FibreMap.frame_exists (j : D.I) (hj : LandsIn (b.point 0) (D.L.opens j)) :
    Nonempty (b.LocalFrame j) := by
  obtain ⟨u,hu⟩ := b.sections
  obtain ⟨i,hi⟩ := (X.coords.hasFieldCoords 0).exists_ne_zero
  exact ⟨⟨u,hu,i,hi,hj⟩⟩

namespace FibreMap.LocalFrame
variable {b} {j : D.I} (V : b.LocalFrame j)

def factor (z : TorusSpace E) : ℂ :=
  X.θ z V.i * V.u (V.i,j) (of ℂ) (atGeneric X.u.expMap z)

lemma factor_analytic : AnalyticAt ℂ V.factor 0 := by
  have hθ : AnalyticAt ℂ (fun z => X.θ z V.i) 0 :=
    analyticAt_of_eventually_differentiableAt (.of_forall (X.coords.mem_thetaSpace V.i).1)
  refine hθ.mul ((X.u.holomorphicAt 0) (V.lift.1.1.1 (V.i,j)) ?_).2
  exact landsIn_inf.mpr ⟨((X.coords.hasFieldCoords 0) V.i).1.mpr
    (isUnit_iff_ne_zero.mpr V.nonzero),landsIn_preimage.mpr V.inside⟩

lemma factor_ne : V.factor 0 ≠ 0 := by
  refine mul_ne_zero V.nonzero (V.lift.1.2 (V.i,j) _ _ ?_).ne_zero
  exact landsIn_inf.mpr ⟨((X.coords.hasFieldCoords 0) V.i).1.mpr
    (isUnit_iff_ne_zero.mpr V.nonzero),landsIn_preimage.mpr V.inside⟩

lemma factor_read (q : D.Sections) : X.read q =ᶠ[𝓝 0]
    fun z => q.val j (of ℂ) (b.point z) * V.factor z := by
  have hθ : ContinuousAt (fun z => X.θ z V.i) 0 :=
    (X.coords.mem_thetaSpace V.i).1.continuous.continuousAt
  filter_upwards [hθ.eventually_ne V.nonzero, (b.holomorphic (q.property.1.1 j) V.inside).1]
    with z hz hj
  have ht := (thetaEval_eq_iff X.coords (X.sectionOf q) (X.read q)).mp rfl V.i z hz
  rw [V.lift.2 q V.i j _ _ (((X.coords.hasFieldCoords z) V.i).1.mpr
    (isUnit_iff_ne_zero.mpr hz)) hj] at ht
  rw [← (eq_div_iff hz).mp ht, factor, FibreMap.point]
  ring

end FibreMap.LocalFrame
end PowerBase

variable {I E : Type} [Fintype I] [Field E] [CMType E]

def scaled (e : InfinitePlace E ≃ I) (s : I → ℂ) (z : I → ℂ) : TorusSpace E :=
  fun i => s (e i.1) * z (e i.1)

omit [Fintype I] in
@[simp] lemma scaled_zero (e : InfinitePlace E ≃ I) (s : I → ℂ) : scaled e s 0 = 0 := by
  ext
  simp [scaled]

lemma scaled_analytic (e : InfinitePlace E ≃ I) (s : I → ℂ) :
    AnalyticAt ℂ (scaled e s) 0 := by
  apply AnalyticAt.pi
  intro i
  exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ)
    (e i.1)).analyticAt 0)

end Colmez.Vacuum
