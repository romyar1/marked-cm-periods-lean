import ColmezArithmetic.SeparationExpansionGauge
import ColmezArithmetic.SeparationExpansionRead

/-!
# Expansion in a corrected local coordinate

An arbitrary regular coefficient and the common level-one factor
give a power-section expansion in all degrees.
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
    {b : D.FibreMap X} {b' : D'.FibreMap Y} {j : D.I}
    (V : b.LocalFrame j)
    {I : Type} [Fintype I] (e : InfinitePlace E ≃ I) (r : I → ℂ)

variable {V e r}

set_option maxHeartbeats 850000 in
theorem Root.adjusted {F : MvPowerSeries I ℂ} (hf : V.Root e r F)
    {U : D'.A.left.Opens} {g : PointFn D'.A.left} (hg : g.IsRegularOn U)
    (hin : LandsIn (b'.point 0) U) (q : D'.Sections)
    (hread : Y.read q =ᶠ[𝓝 0] fun z => g (of ℂ) (b'.point z) * V.factor z ^ (N^2))
    {Q : MvPowerSeries I ℂ} (hq : b'.Along e r g Q) (v : I → ℂ) :
    taylorAtZero (fun z : ℂ => Y.read q (scaled e r (z • v))) =
      line v (Q * F ^ ((2 * N) ^ 2)) := by
  let w (z : ℂ) := scaled e r (z • v)
  have ht : AnalyticAt ℂ (fun z : ℂ => z • v) 0 := by fun_prop
  have hs : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (scaled e r) ((0 : ℂ) • v) by simpa using scaled_analytic e r).comp
      (f := fun z : ℂ => z • v) ht
  have hw0 : w 0 = 0 := by simp [w]
  have htend : Tendsto w (𝓝 0) (𝓝 0) := hw0 ▸ hs.continuousAt.tendsto
  let a (z : ℂ) := g (of ℂ) (b'.ray e r v z)
  let f (z : ℂ) := V.factor (w z)
  have ha : AnalyticAt ℂ a 0 :=
    (b'.ray_holomorphic e r v hg (by simpa using hin)).2
  have hfa : AnalyticAt ℂ f 0 :=
    (show AnalyticAt ℂ V.factor (w 0) by rw [hw0]; exact V.factor_analytic).comp (f := w) hs
  have he : (fun z : ℂ => Y.read q (scaled e r (z • v))) =ᶠ[𝓝 0]
      (fun z => a z * f z ^ (N^2)) := htend.eventually hread
  have he' : taylorAtZero f = line v F ^ 4 := hf.2 v
  have ha' : taylorAtZero a = line v Q := (hq v).symm
  rw [taylor_eq_of_germ he,taylorAtZero_mul (g := fun z => f z ^ (N^2)) ha (hfa.pow (N^2)),taylorAtZero_pow hfa,
    ha',he',← pow_mul,show 4 * N^2 = (2*N)^2 by ring]
  simp only [line,map_mul,map_pow]

end PowerBase.FibreMap.LocalFrame
end Colmez.Vacuum
