import ColmezArithmetic.SeparationExpansionTangent
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Transport of ordinary regular germs

Equality on the marked tangent basis implies equality in all
orders for every regular function near the identity. The proof
first applies the formal group argument along a single line and
then uses all lines to recover the multivariate series.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase N} {E E' : Type} [Field E] [Field E'] [CMType E] [CMType E']
    {X : PullbackModel E N D.Sections D.J} {Y : PullbackModel E' N D.Sections D.J}
    (b : D.FibreMap X) (b' : D.FibreMap Y)
    {I : Type} [Fintype I] (e : InfinitePlace E ≃ I) (e' : InfinitePlace E' ≃ I)
    (r r' : I → ℂ)

def Along (g : PointFn D.A.left) (P : MvPowerSeries I ℂ) : Prop :=
  ∀ v, line v P = taylorAtZero (fun z => g (of ℂ) (b.ray e r v z))

lemma regular_analytic {U : D.A.left.Opens} {g : PointFn D.A.left}
    (hg : g.IsRegularOn U) (hU : LandsIn (b.point 0) U) :
    AnalyticAt ℂ (fun w => g (of ℂ) (b.point (scaled e r w))) 0 := by
  have hp : HolomorphicAt b.point (scaled e r 0) := by simpa using b.holomorphic
  exact (hp.comp (g := scaled e r) (scaled_analytic e r) hg (by simpa using hU)).2

lemma exists_along {U : D.A.left.Opens} {g : PointFn D.A.left}
    (hg : g.IsRegularOn U) (hU : LandsIn (b.point 0) U) :
    ∃ P, b.Along e r g P := exists_lineTaylor (b.regular_analytic e r hg hU)

lemma first_sum {U : D.A.left.Opens} {g : PointFn D.A.left} (hg : g.IsRegularOn U)
    (hU : LandsIn (b.point 0) U) (v : I → ℂ) :
    b.first e r g v = ∑ i, v i * b.first e r g (Pi.single i 1) := by
  let f (w : I → ℂ) := g (of ℂ) (b.point (scaled e r w))
  have h (w : I → ℂ) : b.first e r g w = fderiv ℂ f 0 w := by
    have hf : DifferentiableAt ℂ f (0 + (0 : ℂ) • w) := by
      simpa using (b.regular_analytic e r hg hU).differentiableAt
    simpa only [zero_add,zero_smul] using! hf.deriv_comp_add_smul
  simp only [h]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul,← map_smul]
  apply congrArg (fderiv ℂ f 0)
  funext j
  by_cases hij : j = i <;> simp [hij]

variable {b b' e e' r r'}

set_option maxHeartbeats 850000 in
theorem Along.map {g : PointFn D.A.left} {P Q : MvPowerSeries I ℂ}
    (hP : b.Along e r g P) (hQ : b'.Along e' r' g Q)
    (τ : ℂ ≃+* ℂ) (hτ : b'.embedding = (τ : ℂ →+* ℂ).comp b.embedding)
    {U : D.A.left.Opens} (ha : IsAffineOpen U) (hx : LandsIn (b.point 0) U)
    (hy : LandsIn (b'.point 0) U)
    (ht : ∀ (a : Γ(D.A.left,U)) (i : I),
      τ (b.first e r (PointFn.ofSection a) (Pi.single i 1)) =
        b'.first e' r' (PointFn.ofSection a) (Pi.single i 1))
    {V : D.A.left.Opens} (hg : g.IsRegularOn V) (hV : LandsIn (b.point 0) V)
    (hV' : LandsIn (b'.point 0) V) :
    P.map (τ : ℂ →+* ℂ) = Q := by
  apply lines_determine
  intro w
  let v : I → ℂ := τ.symm ∘ w
  have hv : (τ : ℂ →+* ℂ) ∘ v = w := funext fun i => τ.apply_symm_apply _
  rw [← hv,line_map,hP,hQ]
  obtain ⟨x,htx⟩ := exists_taylorArc (b.ray_holomorphic e r v)
  obtain ⟨y,hty⟩ := exists_taylorArc (b'.ray_holomorphic e' r' ((τ : ℂ →+* ℂ) ∘ v))
  have hr := b.map_ray b' e e' r r' (τ : ℂ →+* ℂ) hτ ha hx v _ (fun a => by
    rw [first_sum _ _ _ (PointFn.isRegularOn_ofSection a) hx,
      first_sum _ _ _ (PointFn.isRegularOn_ofSection a) hy,map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul τ _ _).trans
      (congrArg (τ (v i) * ·) (ht a i))) htx hty
  obtain ⟨hx',he⟩ := htx V g hg (by simpa using hV)
  have he' := (hty V g hg (by simpa using hV')).2
  rw [← he,← he',← hr]
  exact (hg (ofHom (PowerSeries.map (τ : ℂ →+* ℂ))) _ hx').symm

end PowerBase.FibreMap
end Colmez.Vacuum
