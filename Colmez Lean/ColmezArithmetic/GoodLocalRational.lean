import ColmezArithmetic.GoodLocalGerm

/-!
# Evaluating an actual rational translation over the coefficient extension
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety New.Space Colmez.Vacuum CategoryTheory AlgebraicGeometry NumberField
open CommRingCat Colmez.Vacuum.IntegralSection.Chart CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory
open scoped Classical

variable {E S : Type} {p : ℕ} [Fact p.Prime] [Field E] [CMType E] [WeilData E] [CommRing S]
    {b : S →+* (valRingCp p)} {A : Over (Spec (of S))} [AddObj A] [ModuleObj (𝓞 E) A]
    {I : Type} {L : LineBundle A.left I} {s : Spec (of ℂ) ⟶ Spec (of S)}
    (e : TorusSpace E →+ (Over.mk s ⟶ A)) (F : AnalyticFrame (fun z => (e z).left) L)
    (hker : ∀ l ∈ realLattice E Unit, e l = 0)
    (ha : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hol : ∀ z, HolomorphicAt (fun w => (e w).left) z)
    (β : 𝓞 E)
    (hr : ∀ ⦃T : Over (Spec (of S))⦄ (x y : T ⟶ A),
      L.picClass.pairing (β • x) y = L.picClass.pairing x (star β • y))
    (hβ : ∀ z, e (diagonal β z) = β • e z)

open MvPowerSeries SeriesPoint Ordinary

variable {J T : Type} [Fintype J] [Fintype T] (W : (J → ℂ) → TorusSpace E)
    (hW : AnalyticAt ℂ W 0) (hz : W 0 = 0)
    (ξ : ℂ ≃+* ℂ_[p]) (P : Parameters J T p) (q : disc (ofHom b) T ⟶ A)

set_option maxHeartbeats 750000 in
include hker ha hol hr hβ hW hz in
theorem rational_cell [IsProper (extended A (ofHom b)).hom]
    (hbase : specMap (complexScalar ξ) ≫ Spec.map (ofHom b) = s)
    (hx : TaylorPoint (transported ξ P.zero q).left (fun w => (e (W w)).left))
    {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → E) (hγ : (star β : E) • γ ∈ idealLattice E Unit)
    (t : L.H0 S) (k : TorusSpace E → ℂ)
    (hk : ∀ z, ∃ j, LandsIn (e z).left (L.opens j) ∧
      k z = F.value z j * t.val j (of ℂ) (e z).left)
    {i : I} (hi : LandsIn (0 : Over.mk (Spec.map (ofHom b)) ⟶ A).left (L.opens i))
    (h₀ : LandsIn (e 0).left (L.opens i)) {V : MvPowerSeries J ℂ}
    (hV : Taylor V (fun w => ratShift γ k (diagonal β (W w)))) :
    ExtendedCell ξ P q (fun w => F.value (diagonal β (W w)) i) V := by
  let _ := localArc ξ
  obtain ⟨u,h⟩ := exists_integral_exp (b := ofHom b) hbase e
  refine ⟨fun w => atGeneric u (W w),?_,?_⟩
  · apply TaylorPoint.localize ξ P.zero _ (fun w => atGeneric_base u (W w))
    simp only [h]
    exact hx
  exact integral_cell e F hker ha hol β hr hβ u h W hW hz hn he γ hγ t k hk hi h₀ hV


end Colmez.Local.FrameReading
