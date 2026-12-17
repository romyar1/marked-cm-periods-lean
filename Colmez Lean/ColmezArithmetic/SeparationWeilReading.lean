import ColmezArithmetic.SeparationWeilFace
import ColmezArithmetic.SeparationTripleConstant

/-!
# Algebraic reading of the Riemann phase at every division pair

The restriction of the integral comparison to the N-torsion square
reads the Riemann phase, after division by its value at the origin.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
open Refinement
namespace WeilComparison
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type} (L : LineBundle A.left I)
    {T : Over S} {N : ℕ} (x y : T ⟶ A) (i j k : I)

theorem comm_inside (hx : N • x = 0) (hy : N • y = 0)
    (hi : LandsIn x.left (L.opens i)) (hj : LandsIn y.left (L.opens j))
    (hk : LandsIn (0 : T ⟶ A).left (L.opens k)) :
    LandsIn (lift x (lift y 0)).left ((commLine L N).opens (commIndex i j k)) := by
  refine landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨landsIn_preimage.mpr ?_,landsIn_preimage.mpr ?_⟩,landsIn_preimage.mpr ?_⟩,
    landsIn_inf.mpr ⟨landsIn_inf.mpr
    ⟨landsIn_preimage.mpr ?_,landsIn_preimage.mpr ?_⟩,landsIn_preimage.mpr ?_⟩⟩
  all_goals simp only [← Over.comp_left,first,second,comp_add,natCast_zsmul,
      AddMonObj.comp_nsmul,lift_fst,lift_snd_assoc,hx,hy,zero_add,add_zero]
  all_goals assumption

abbrev triple {V : Type} [FinComplexSpace V] (x y : V) := ![x,y,0]

private theorem mul_eq {u w v : ℂ} (hv : v ≠ 0) (h : v⁻¹*u = w) : u = v*w := by
  rw [← h,← mul_assoc,mul_inv_cancel₀ hv,one_mul]

end WeilComparison
namespace IntegralSection.Chart
open WeilComparison
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
    {D : RealComplexForm (TorusSpace E)} {χ : TorusSpace E → ℂ}
    {N : ℕ} (x y : TorusSpace E)

set_option maxHeartbeats 1600000 in
theorem comm_reading (hc : C.Covers) (aut : F.Multiplier (realLattice E Unit) D χ)
    (hD : IsAppellHumbert (L := realLattice E Unit) D χ)
    {u : ((H.I × H.I) × H.I) × ((H.I × H.I) × H.I) → PointFn (Triple B.A).left}
    (hu : (commLine H.bundle N).IsFrame u) (hx : N • x ∈ realLattice E Unit)
    (hy : N • y ∈ realLattice E Unit) (i j k : H.I)
    (hi : LandsIn (C.e x).left (H.bundle.opens i)) (hj : LandsIn (C.e y).left (H.bundle.opens j))
    (hk : LandsIn (C.e 0).left (H.bundle.opens k)) :
    u (commIndex i j k) (of ℂ) (lift (C.e x) (lift (C.e y) 0)).left =
      D.riemannPhase (N • x) y * u (commIndex k k k) (of ℂ) (0 : Over.mk (complexBase σ) ⟶ Triple B.A).left := by
  obtain ⟨G,hG,hval⟩ := comm_frame N F aut hD
  have h₀ := hk
  rw [map_zero] at h₀
  have hh : tripleMap C.e (triple x y) = lift (C.e x) (lift (C.e y) 0) := by
    change lift (C.e x) (lift (C.e y) (C.e 0)) = _
    rw [map_zero]
  have hi' := comm_inside H.bundle (C.e x) (C.e y) i j k
    ((map_nsmul C.e N x).symm.trans ((C.kernel _).mpr hx))
    ((map_nsmul C.e N y).symm.trans ((C.kernel _).mpr hy)) hi hj h₀
  have h₀' := rosati_zero H.bundle (N : ℤ) (N : ℤ) h₀
  have h := Refinement.frame_compare (tripleMap C.e) (triple_ker _ C.kernel)
    (triple_hol C.e hc.1) _ G hu hG (triple x y) 0 (commIndex i j k) (commIndex k k k)
    (by rw [hh]; exact hi') (by rw [map_zero]; exact h₀')
  have hz : G.value 0 (commIndex k k k) = 1 := by
    have nz := F.nonzero _ _ hk
    simp only [hval,Pi.zero_apply,smul_zero,zero_add]
    exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero nz nz) nz)
  have ht : G.value (triple x y) (commIndex i j k) = (D.riemannPhase (N • x) y)⁻¹ := by
    have ha (l : TorusSpace E) (hl : l ∈ realLattice E Unit) :
        F.value l k = automorphy D χ l 0 * F.value 0 k := by
      simpa only [zero_add,automorphy] using aut l hl 0 k hk
    rw [hval]
    change F.value (x + N • y) i * F.value (N • x) k * F.value y j *
      (F.value (N • x + y) j * F.value x i * F.value (N • y) k)⁻¹ = _
    rw [add_comm (N • x) y,aut _ hy _ _ hi,aut _ hx _ _ hj,ha _ hx,ha _ hy]
    exact ratio_cancel N x y hD hx hy (F.nonzero _ _ hi) (F.nonzero _ _ hj) (F.nonzero _ _ hk)
  rw [ht,hz,one_mul,hh,map_zero] at h
  exact WeilComparison.mul_eq (by rw [phase_exp N x y hD]; exact Complex.exp_ne_zero _) h

end IntegralSection.Chart
end Colmez.Vacuum
