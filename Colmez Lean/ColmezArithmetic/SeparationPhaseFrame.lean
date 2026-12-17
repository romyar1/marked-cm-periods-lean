import ColmezArithmetic.SeparationRefineMultiplier
import ColmezArithmetic.SeparationIntegralExponential

/-!
# Uniqueness of the normalized frame for a fixed Hermitian form

The two semicharacters need only have absolute value one. The norm of
the frame quotient is periodic, so the quotient itself is constant by
Liouville. This fixes the reading of the section independently of any
choice of phase in the adelic theta functional.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open Filter Topology
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E F L : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ}
    {C : H.Chart σ E} {D : H.Chart τ F} {k : H.I}
    (R : C.Local k) (T : D.Local k) (e : TorusSpace E ≃L[ℂ] TorusSpace F)

private theorem norm_cancel {a b : ℂ} (x y : ℂ) (ha : a ≠ 0) (he : ‖a‖ = ‖b‖) :
    ‖a*x / (b*y)‖ = ‖x/y‖ := by
  rw [norm_div,norm_mul,norm_mul,← he,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ha),norm_div]

set_option maxHeartbeats 1250000 in
theorem Local.unique_reading (hc : C.Covers)
    (ha : R.F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hb : T.F.Multiplier (realLattice F Unit) (fockForm _) (signedFactor F))
    (hp : ∀ z, (D.e (e z)).left = (C.e z).left)
    (hl : ∀ l ∈ realLattice E Unit, e l ∈ realLattice F Unit)
    (hf : ∀ z w, fockForm _ (e z) (e w) = fockForm _ z w)
    (z : TorusSpace E) : C.read H.S z = D.read H.S (e z) := by
  let q (x : TorusSpace E) := R.F.value x (C.index x) / T.F.value (e x) (C.index x)
  have ht (x : TorusSpace E) (i : H.I) (h : LandsIn (C.e x).left (H.bundle.opens i)) :
      LandsIn (D.e (e x)).left (H.bundle.opens i) := by rwa [hp]
  have hq (x : TorusSpace E) (i : H.I) (h : LandsIn (C.e x).left (H.bundle.opens i)) :
      q x = R.F.value x i / T.F.value (e x) i := by
    have hu := T.F.transition _ i (C.index x) (ht x i h) (ht x _ (C.inside x))
    rw [hp] at hu
    have hn : H.bundle.transition i (C.index x) (of ℂ) (C.e x).left ≠ 0 :=
      right_ne_zero_of_mul (hu.symm ▸ T.F.nonzero _ _ (ht x _ (C.inside x)))
    unfold q
    rw [← hu,← R.F.transition x i _ h (C.inside x),
      mul_div_mul_right _ _ hn]
  have hd : Differentiable ℂ q := by
    intro x
    have hi := C.inside x
    obtain ⟨h₀,_⟩ := hc.1 x (H.S.property.1.1 _) hi
    have h₁ := (T.F.analytic (e x) _ (ht x _ hi)).comp (e.analyticAt x)
    apply ((R.F.analytic _ _ hi).div h₁ (T.F.nonzero _ _ (ht x _ hi))).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with y hy
    exact hq y _ hy
  have hk : IsCompact (Set.range fun x => ‖q x‖) := by
    refine IsZLattice.isCompact_range_of_periodic (realLattice E Unit) _ hd.continuous.norm ?_
    intro x l h
    have he : C.e (x + l) = C.e x := by rw [map_add,(C.kernel l).mpr h,add_zero]
    rw [hq (x+l) (C.index x) (by rw [he]; exact C.inside x),hq x _ (C.inside x),
      ha _ h _ _ (C.inside x),map_add,hb _ (hl l h) _ _ (ht x _ (C.inside x))]
    apply norm_cancel _ _ (factor_ne h x)
    rw [factor,norm_mul,norm_mul,(signed_appell (E := E)).norm_eq_one _ h,
      (signed_appell (E := F)).norm_eq_one _ (hl l h),hf,hf]
  have hbnd : Bornology.IsBounded (Set.range q) := by
    obtain ⟨b,hb'⟩ := hk.bddAbove
    refine isBounded_iff_forall_norm_le.mpr ⟨b,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hb' ⟨x,rfl⟩
  have he := hd.apply_eq_apply_of_bounded hbnd z 0
  rw [hq z _ (C.inside z),hq 0 _ R.inside,map_zero,R.rigid,T.rigid,div_one,
    div_eq_one_iff_eq (T.F.nonzero _ _ (ht z _ (C.inside z)))] at he
  rw [← R.reading z _ (C.inside z),← T.reading _ _ (ht z _ (C.inside z)),hp,he]

end Colmez.Vacuum.IntegralSection.Chart
