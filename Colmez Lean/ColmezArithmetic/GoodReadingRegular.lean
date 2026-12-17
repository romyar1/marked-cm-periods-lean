import ColmezArithmetic.GoodReadingTaylor

/-!
# Evaluation of regular functions on all complex rays
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum Filter
open scoped Topology

variable {I : Type} [Fintype I] {X : Scheme.{0}}
    (q : Spec (of (MvPowerSeries I ℂ)) ⟶ X) (x : (I → ℂ) → (Spec (of ℂ) ⟶ X))

/-- The power series point represents the analytic family on every ray at zero. -/
structure TaylorPoint : Prop where
  hol : HolomorphicAt x 0
  along : ∀ v, IsTaylorArc (fun z : ℂ => x (z • v)) (specMap (rayMap v) ≫ q)

variable {q x} {V : X.Opens} {g : PointFn X}

theorem TaylorPoint.regular (h : TaylorPoint q x) (hg : g.IsRegularOn V)
    (hx : LandsIn (x 0) V) (hq : LandsIn q V) :
    Taylor (g _ q) (fun w => g (of ℂ) (x w)) := by
  constructor
  · intro v
    have ha : AnalyticAt ℂ (fun w => g (of ℂ) (x w)) ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact (h.hol hg hx).2
    exact ha.comp (f := fun z : ℂ => z • v) (analyticAt_id.smul analyticAt_const)
  intro v
  have hx' : LandsIn (x ((0 : ℂ) • v)) V := by simpa using hx
  exact (hg (ofHom (rayMap v)) _ hq).symm.trans (h.along v V g hg hx').2

theorem TaylorPoint.near (h : TaylorPoint q x) (hx : LandsIn (x 0) V) (v : I → ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, LandsIn (x (z • v)) V := by
  have ha : HolomorphicAt x ((0 : ℂ) • v) := by simpa using h.hol
  have hz : LandsIn (x ((0 : ℂ) • v)) V := by simpa using hx
  exact (ha.comp (g := fun z : ℂ => z • v) (analyticAt_id.smul analyticAt_const)
    (PointFn.isRegularOn_ofSection 0) hz).1

end Colmez.Local.FrameReading
