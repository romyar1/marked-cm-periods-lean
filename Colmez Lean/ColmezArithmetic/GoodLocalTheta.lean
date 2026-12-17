import ColmezArithmetic.GoodLocalCover
import ColmezArithmetic.GoodThetaReading

/-!
# A translated section over the valuation ring from an integral principal frame
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety New.Space Colmez.Vacuum CategoryTheory AlgebraicGeometry NumberField
open CommRingCat Colmez.Vacuum.IntegralSection.Chart CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory
open scoped Classical

variable {E S R : Type} [Field E] [CMType E] [WeilData E] [CommRing S] [CommRing R]
    [ValuativeArc R] {b : S →+* R} {A : Over (Spec (of S))} [AddObj A] [ModuleObj (𝓞 E) A]
    {I : Type} {L : LineBundle A.left I} {s : Spec (of ℂ) ⟶ Spec (of S)}
    (e : TorusSpace E →+ (Over.mk s ⟶ A)) (F : AnalyticFrame (fun z => (e z).left) L)
    (hker : ∀ l ∈ realLattice E Unit, e l = 0)
    (ha : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (hol : ∀ z, HolomorphicAt (fun w => (e w).left) z)
    (β : 𝓞 E)
    (hr : ∀ ⦃T : Over (Spec (of S))⦄ (x y : T ⟶ A),
      L.picClass.pairing (β • x) y = L.picClass.pairing x (star β • y))
    (hβ : ∀ z, e (diagonal β z) = β • e z)
    (u : TorusSpace E →+ (𝟙_ (Over (Spec (of R))) ⟶ extended A (ofHom b)))
    (h : ∀ z, atGeneric u z ≫ (projection A (ofHom b)).left = (e z).left)

abbrev translatedLine (L : LineBundle A.left I) (b : S →+* R) (β : 𝓞 E) :
    LineBundle (extended A (ofHom b)).left I :=
  (L.pull (projection A (ofHom b)).left).pull (β • 𝟙 (extended A (ofHom b))).left

set_option maxHeartbeats 930000 in
include h hker ha hol hr hβ in
theorem integral_translate [IsProper (extended A (ofHom b)).hom]
    {n : ℕ} (hn : n ≠ 0) (he : star β * β = n)
    (γ : Unit → E) (hγ : (star β : E) • γ ∈ idealLattice E Unit)
    (t : L.H0 S) (k : TorusSpace E → ℂ)
    (hk : ∀ z, ∃ j, LandsIn (e z).left (L.opens j) ∧
      k z = F.value z j * t.val j (of ℂ) (e z).left) :
    ∃ r : (translatedLine L b β).H0 R, ∀ z i, LandsIn (e (diagonal β z)).left (L.opens i) →
      F.value (diagonal β z) i * r.val i (of ℂ) (atGeneric u z) =
        ratShift γ k (diagonal β z) := by
  let π : (extended A (ofHom b)).left ⟶ A.left := (projection A (ofHom b)).left
  let G : AnalyticFrame (atGeneric u) (L.pull π) := F.pull π (ContinuousLinearMap.id ℂ _) h
  have hG : G.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E) := by
    intro l hl z j hj
    exact ha _ hl z j (by change LandsIn (e z).left _; rw [← h]; exact landsIn_preimage.mp hj)
  let t' : (L.pull π).H0 R := pullSections (X := A) (X' := extended A (ofHom b)) (f := π) b (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (Spec.map (ofHom b))).isPullback.w rfl t
  have hl (v : TorusSpace E) (j : I) (hv : LandsIn (e v).left (L.opens j)) :
      LandsIn (atGeneric u v) ((L.pull π).opens j) := by
    apply landsIn_preimage.mpr
    rwa [show atGeneric u v ≫ π = _ from h v]
  have hk₀ (z : TorusSpace E) : ∃ j, LandsIn (atGeneric u z) ((L.pull π).opens j) ∧
      k z = G.value z j * t'.val j (of ℂ) (atGeneric u z) := by
    obtain ⟨j,hj,hk'⟩ := hk z
    refine ⟨j,hl _ _ hj,?_⟩
    rw [hk',← h z]
    rfl
  obtain ⟨r,hread⟩ := ThetaLift.translate_reading (A := extended A (ofHom b)) (L := L.pull π) u G
    (fun l hl => integral_period e u h (hker l hl)) hG (integral_hol e u h hol) β
    (integral_adjoint L (ofHom b) β (star β) hr)
    (integral_action e u h β (diagonal β) (fun z => (hβ z).symm)) hn he γ hγ t' k hk₀
  exact ⟨r,fun z i hi => hread z i (hl _ _ hi)⟩

end Colmez.Local.FrameReading
