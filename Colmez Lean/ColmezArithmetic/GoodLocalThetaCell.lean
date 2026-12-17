import ColmezArithmetic.GoodLocalTheta
import ColmezArithmetic.GoodLocalOrigin
import ColmezArithmetic.GoodReadingCell

/-!
# The analytic cell of a rationally translated pullback in a local integral chart
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety New.Space Colmez.Vacuum CategoryTheory AlgebraicGeometry NumberField
open CommRingCat Colmez.Vacuum.IntegralSection.Chart CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory
open scoped Classical

variable {E S : Type} {p : ℕ} [Fact p.Prime] [Field E] [CMType E] [WeilData E] [CommRing S]
    [ValuativeArc (valRingCp p)] {b : S →+* (valRingCp p)} {A : Over (Spec (of S))} [AddObj A] [ModuleObj (𝓞 E) A]
    {I : Type} {L : LineBundle A.left I} {s : Spec (of ℂ) ⟶ Spec (of S)}
    (e : TorusSpace E →+ (Over.mk s ⟶ A)) (F : AnalyticFrame (fun z => (e z).left) L)
    (hker : ∀ l ∈ realLattice E Unit, e l = 0)
    (ha : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hol : ∀ z, HolomorphicAt (fun w => (e w).left) z)
    (β : 𝓞 E)
    (hr : ∀ ⦃T : Over (Spec (of S))⦄ (x y : T ⟶ A),
      L.picClass.pairing (β • x) y = L.picClass.pairing x (star β • y))
    (hβ : ∀ z, e (diagonal β z) = β • e z)
    (u : TorusSpace E →+ (𝟙_ (Over (Spec (of (valRingCp p)))) ⟶ extended A (ofHom b)))
    (h : ∀ z, atGeneric u z ≫ (projection A (ofHom b)).left = (e z).left)

open MvPowerSeries Filter
open scoped Topology

variable {J : Type} [Fintype J] (W : (J → ℂ) → TorusSpace E)
    (hW : AnalyticAt ℂ W 0) (hz : W 0 = 0)

set_option maxHeartbeats 730000 in
include h hker ha hol hr hβ hW hz in
theorem integral_cell [IsProper (extended A (ofHom b)).hom]
    {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → E) (hγ : (star β : E) • γ ∈ idealLattice E Unit)
    (t : L.H0 S) (k : TorusSpace E → ℂ)
    (hk : ∀ z, ∃ j, LandsIn (e z).left (L.opens j) ∧
      k z = F.value z j * t.val j (of ℂ) (e z).left)
    {i : I} (hi : LandsIn (0 : Over.mk (Spec.map (ofHom b)) ⟶ A).left (L.opens i))
    (h₀ : LandsIn (e 0).left (L.opens i)) {V : MvPowerSeries J ℂ}
    (hV : Taylor V (fun w => ratShift γ k (diagonal β (W w)))) :
    AnalyticCell (fun w => atGeneric u (W w))
      (fun w => F.value (diagonal β (W w)) i) (𝟙 (of (valRingCp p))) V := by
  obtain ⟨r,hr'⟩ := integral_translate e F hker ha hol β hr hβ u h hn he γ hγ t k hk
  refine ⟨1,I,translatedLine L b β,r.val,i,_,Nat.coprime_one_right _,r.property.1,
    pull_open L β hi,hV,?_⟩
  have ha' : AnalyticAt ℂ (fun w => diagonal β (W w)) 0 :=
    ((diagonal β).analyticAt _).comp hW
  have h₀' : LandsIn (e (diagonal β (W 0))).left (L.opens i) := by rwa [hz,map_zero]
  have ho := ((hol _).comp ha' (PointFn.isRegularOn_ofSection 0) h₀').1
  filter_upwards [ho] with w hw
  simp only [Nat.cast_one,one_smul,one_pow,pow_one]
  exact (hr' _ i hw).symm


end Colmez.Local.FrameReading
