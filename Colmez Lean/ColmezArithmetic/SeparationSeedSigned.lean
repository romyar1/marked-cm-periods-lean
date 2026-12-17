import ColmezArithmetic.SeparationSeedFrame

/-!
# Recovering the frame multiplier from one signed section

The nonzero section determines the automorphy factor off its zero
divisor. Analyticity of the reading gives a dense complement and
continuity of the local frames extends the identity across the divisor.
-/
noncomputable section
open New New.Space New.Variety New.ThetaTori NumberField CategoryTheory AlgebraicGeometry CommRingCat
open Filter Topology New.WeilData
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L]
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (K : H.Chart σ E)

structure Local (j : H.I) where
  F : AnalyticFrame (fun z => (K.e z).left) H.bundle
  frame : ∀ z, F.value z (K.index z) = (K.frame z).val
  inside : LandsIn (K.e 0).left (H.bundle.opens j)
  rigid : F.value 0 j = 1

set_option maxHeartbeats 700000 in
theorem signed_type (h : K.Signed) : ∃ χ : TorusSpace E → ℂ,
    IsAppellHumbert (L := realLattice E Unit) (fockForm _) χ ∧
    K.read H.S ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) χ (fockForm _) := by
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  exact ⟨_,isAppellHumbert_realLattice hb,(mem_thetaSpace_iff_isThetaFunction hb).2 h.1⟩

theorem often_nonzero (h : K.Signed) (z : TorusSpace E) :
    ∃ᶠ w in 𝓝 z, K.read H.S w ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (K.read H.S) Set.univ :=
    fun _ _ => analyticAt_of_eventually_differentiableAt (.of_forall h.1.differentiable)
  intro hz
  exact h.2 (ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const)
    (hz.mono fun _ he => not_ne_iff.mp he))

namespace Local
variable {K} {j : H.I} (U : K.Local j)

theorem reading (z : TorusSpace E) (i : H.I) (hi : LandsIn (K.e z).left (H.bundle.opens i)) :
    U.F.value z i * H.S.val i (of ℂ) (K.e z).left = K.read H.S z := by
  rw [H.S.property.1.2 i (K.index z) _ _ hi (K.inside z),← mul_assoc,
    U.F.transition z i (K.index z) hi (K.inside z),U.frame]
  rfl

set_option maxHeartbeats 1000000 in
theorem multiplier (hk : K.Signed) (hol : ∀ z, HolomorphicAt (fun w => (K.e w).left) z)
    {χ : TorusSpace E → ℂ}
    (hw : K.read H.S ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) χ (fockForm _)) :
    U.F.Multiplier (realLattice E Unit) (fockForm _) χ := by
  intro l hl z i hi
  let m (w : TorusSpace E) := χ l * Complex.exp (fockForm _ l w + fockForm _ l l / 2)
  have hp (w : TorusSpace E) : K.e (w + l) = K.e w := by
    rw [map_add,(K.kernel l).mpr hl,add_zero]
  have hc : ContinuousAt (fun w => U.F.value (w + l) i) z :=
    (U.F.analytic (z + l) i (by rw [hp]; exact hi)).continuousAt.comp
      (f := fun w : TorusSpace E => w + l) (continuousAt_id.add continuousAt_const)
  have hm : ContinuousAt (fun w => m w * U.F.value w i) z := by
    have h₀ : ContinuousAt m z := by unfold m; fun_prop
    exact h₀.mul (U.F.analytic z i hi).continuousAt
  apply tendsto_nhds_unique_of_frequently_eq hc hm
  have he := (hol z (H.S.property.1.1 i) hi).1
  refine ((K.often_nonzero hk z).and_eventually he).mono ?_
  rintro w ⟨hw₀,hiw⟩
  have hn : H.S.val i (of ℂ) (K.e w).left ≠ 0 := by
    intro h
    exact hw₀ (by rw [← U.reading w i hiw,h,mul_zero])
  apply mul_right_cancel₀ hn
  have hs := U.reading (w+l) i (by rw [hp]; exact hiw)
  rw [hp,hw.2 l hl w] at hs
  rw [mul_assoc (m w),U.reading w i hiw]
  exact hs

end Local
end Colmez.Vacuum.IntegralSection.Chart
