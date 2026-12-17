import ColmezArithmetic.SeparationRefineTensor

/-!
# The analytic coefficient of an integral translation isomorphism
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety Colmez.Vacuum CategoryTheory AlgebraicGeometry CommRingCat Complex Filter Topology
open scoped Classical

variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I : Type}
    {L : LineBundle X I} {t : V → (Spec (of ℂ) ⟶ X)}
    (F : AnalyticFrame t L) {a : V} {f : X ⟶ X}
    (hf : ∀ z, t (z+a) = t z ≫ f) {w : I × I → PointFn X}
    (hw : (L.mul (L.pull f).inv).IsFrame w)
    (hol : ∀ z, HolomorphicAt t z)

/-- Pullback along an affine translation on the covering vector space. -/
def shifted : AnalyticFrame t (L.pull f) where
  value z i := F.value (z+a) i
  nonzero z i hi := F.nonzero _ _ ((hf z).symm ▸ landsIn_preimage.mp hi)
  analytic z i hi := (F.analytic _ _ ((hf z).symm ▸ landsIn_preimage.mp hi)).comp
    ((analyticAt_id (𝕜 := ℂ) (z := z)).add (analyticAt_const (v := a)))
  transition z i j hi hj := by
    simpa only [LineBundle.pull_transition,PointFn.pull,← hf] using
      F.transition (z+a) i j ((hf z).symm ▸ landsIn_preimage.mp hi)
        ((hf z).symm ▸ landsIn_preimage.mp hj)

include hf hw hol in
theorem exists_ratio :
    ∃ g : V → ℂ, Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z i j, LandsIn (t z) (L.opens i) → LandsIn (t (z+a)) (L.opens j) →
        g z * F.value (z+a) j = F.value z i * w (i,j) (of ℂ) (t z) := by
  let D := L.mul (L.pull f).inv
  let G := F.mul (shifted F hf).inv
  choose b hb using fun z => D.exists_landsIn (t z)
  let g (z : V) := G.value z (b z) * w (b z) (of ℂ) (t z)
  have hg (z : V) (k : I × I) (hk : LandsIn (t z) (D.opens k)) :
      g z = G.value z k * w k (of ℂ) (t z) := by
    rw [hw.1.2 k (b z) _ _ hk (hb z),← mul_assoc,G.transition _ _ _ hk (hb z)]
  refine ⟨g,fun z => ?_,fun z => mul_ne_zero (G.nonzero _ _ (hb z))
    (hw.2 _ _ _ (hb z)).ne_zero,fun z i j hi hj => ?_⟩
  · obtain ⟨ho,ha⟩ := hol z (hw.1.1 (b z)) (hb z)
    apply ((G.analytic z _ (hb z)).mul ha).differentiableAt.congr_of_eventuallyEq
    filter_upwards [ho] with v hv
    exact hg v _ hv
  · have h : LandsIn (t z) (D.opens (i,j)) :=
      landsIn_inf.mpr ⟨hi,landsIn_preimage.mpr ((hf z) ▸ hj)⟩
    rw [hg z _ h]
    change F.value z i * (F.value (z+a) j)⁻¹ * _ * F.value (z+a) j = _
    rw [mul_right_comm,mul_assoc _ _ (F.value (z+a) j),inv_mul_cancel₀ (F.nonzero _ _ hj),mul_one]


end Colmez.Local.ThetaLift
