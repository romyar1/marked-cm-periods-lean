import ColmezArithmetic.SeparationRefineTensor
import ColmezArithmetic.SeparationIntegralLift

/-!
# Comparison with the algebraic normalization at zero

Evaluate any algebraic frame of a line against its periodic analytic
trivialization. The result is a single entire function on the torus,
so the constant is the value at the origin.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open Filter Topology
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E) {I : Type} (D : LineBundle B.A.left I)
    (F : AnalyticFrame (fun z => (C.e z).left) D) {u : I → PointFn B.A.left}

set_option maxHeartbeats 1050000 in
theorem frame_constant (hc : C.Covers) (hu : D.IsFrame u)
    (per : F.Transforms (realLattice E Unit) (fun _ _ => 1))
    (z w : TorusSpace E) (i j : I)
    (hi : LandsIn (C.e z).left (D.opens i)) (hj : LandsIn (C.e w).left (D.opens j)) :
    F.value z i * u i (of ℂ) (C.e z).left = F.value w j * u j (of ℂ) (C.e w).left := by
  choose a ha using fun x => D.exists_landsIn (C.e x).left
  let g (x : TorusSpace E) := F.value x (a x) * u (a x) (of ℂ) (C.e x).left
  have hg (x : TorusSpace E) (k : I) (hk : LandsIn (C.e x).left (D.opens k)) :
      g x = F.value x k * u k (of ℂ) (C.e x).left := by
    rw [hu.1.2 k (a x) _ _ hk (ha x),← mul_assoc,F.transition _ _ _ hk (ha x)]
  have hd : Differentiable ℂ g := by
    intro x
    obtain ⟨h₀,h₁⟩ := hc.1 x (hu.1.1 (a x)) (ha x)
    apply ((F.analytic x (a x) (ha x)).mul h₁).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with y hy
    exact hg y _ hy
  have hb : IsCompact (Set.range g) := by
    refine IsZLattice.isCompact_range_of_periodic (realLattice E Unit) g hd.continuous ?_
    intro x l hl
    have he : C.e (x+l) = C.e x := by rw [map_add,(C.kernel _).mpr hl,add_zero]
    rw [hg (x+l) (a x) (by rw [he]; exact ha x),per _ hl x _ (ha x),one_mul,he,hg x _ (ha x)]
  rw [← hg _ i hi,← hg _ j hj]
  exact hd.apply_eq_apply_of_bounded hb.isBounded z w

end Colmez.Vacuum.IntegralSection.Chart
