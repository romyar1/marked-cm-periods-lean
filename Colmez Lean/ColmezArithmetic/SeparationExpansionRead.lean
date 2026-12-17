import ColmezArithmetic.SeparationExpansionPower
import ColmezArithmetic.SeparationExpansionRegular

/-!
# The power-section expansion on a marked fibre

The frame is determined at level one. The tensor-power comparison
supplies the same frame to the required exponent at every level.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap.LocalFrame
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}
    {E : Type} [Field E] [CMType E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y} {j : D.I} {k : D'.I}
    (V : b.LocalFrame j) (W : b'.LocalFrame k)
    {I : Type} [Fintype I] (e : InfinitePlace E ≃ I) (r : I → ℂ)

def Root (P : MvPowerSeries I ℂ) : Prop :=
  P.constantCoeff = 1 ∧ ∀ v : I → ℂ,
    taylorAtZero (fun c : ℂ => V.factor (scaled e r (c • v))) = line v P ^ 4

theorem root_exists (hV : V.factor 0 = 1) : ∃ P, V.Root e r P := by
  have h : AnalyticAt ℂ V.factor (scaled e r 0) := by simpa using V.factor_analytic
  exact frame_root (h.comp (f := scaled e r) (scaled_analytic e r))
    (by simp [hV])

variable {V W e r}

set_option maxHeartbeats 850000 in
theorem Root.expansion {F : MvPowerSeries I ℂ} (hf : V.Root e r F)
    (hp : V.IsPower W) (hl : Y.u.lattice ≤ X.u.lattice)
    (hv : V.factor 0 = 1) (hw : W.factor 0 = 1)
    (q : D'.Sections) {Q : MvPowerSeries I ℂ} (hq : b'.Along e r (q.val k) Q) (v : I → ℂ) :
    taylorAtZero (fun z : ℂ => Y.read q (scaled e r (z • v))) =
      line v (Q * F ^ ((2 * N) ^ 2)) := by
  let w (z : ℂ) := scaled e r (z • v)
  have ht : AnalyticAt ℂ (fun z : ℂ => z • v) 0 := by fun_prop
  have hs : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (scaled e r) ((0 : ℂ) • v) by simpa using scaled_analytic e r).comp
      (f := fun z : ℂ => z • v) ht
  have hw0 : w 0 = 0 := by simp [w]
  have htend : Tendsto w (𝓝 0) (𝓝 0) := hw0 ▸ hs.continuousAt.tendsto
  have hread := W.factor_read q
  have hpow := V.factor_power W hp hl hv hw
  let a (z : ℂ) := q.val k (of ℂ) (b'.ray e r v z)
  let f (z : ℂ) := V.factor (w z)
  have ha : AnalyticAt ℂ a 0 :=
    (b'.ray_holomorphic e r v (q.property.1.1 k) (by simpa using W.inside)).2
  have hfa : AnalyticAt ℂ f 0 :=
    (show AnalyticAt ℂ V.factor (w 0) by rw [hw0]; exact V.factor_analytic).comp (f := w) hs
  have he : (fun z : ℂ => Y.read q (scaled e r (z • v))) =ᶠ[𝓝 0]
      (fun z => a z * f z ^ (N^2)) := by
    filter_upwards [htend.eventually hread,htend.eventually hpow] with z hz hz'
    exact hz.trans (congrArg (a z * ·) hz')
  have he' : taylorAtZero f = line v F ^ 4 := hf.2 v
  have ha' : taylorAtZero a = line v Q := (hq v).symm
  rw [taylor_eq_of_germ he,taylorAtZero_mul (g := fun z => f z ^ (N^2)) ha (hfa.pow (N^2)),taylorAtZero_pow hfa,
    ha',he',← pow_mul,show 4 * N^2 = (2*N)^2 by ring]
  simp only [line,map_mul,map_pow]

end PowerBase.FibreMap.LocalFrame
end Colmez.Vacuum
