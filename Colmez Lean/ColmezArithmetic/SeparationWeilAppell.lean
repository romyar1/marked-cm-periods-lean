import ColmezArithmetic.SeparationSignAppell

/-!
# Appell–Humbert data on the original arithmetic line

The chosen presentation gives a uniformization of the actual complex
fibre. Pulling the integral line there and reading the resulting frame
back on the given period cover preserves the transition functions.
-/
noncomputable section
open New New.Variety New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.Vacuum
namespace AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X Y : Scheme.{0}} {I : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {q : V → (Spec (of ℂ) ⟶ Y)} {L : LineBundle X I}
    (r : Y ⟶ X) (hr : ∀ z, q z ≫ r = p z) (G : AnalyticFrame q (L.pull r))

omit [FinComplexSpace V] in
include hr in
theorem inside {z : V} {i : I} (hi : LandsIn (p z) (L.opens i)) :
    LandsIn (q z) ((L.pull r).opens i) := by
  rw [← hr] at hi
  exact landsIn_preimage.mpr hi

def project : AnalyticFrame p L where
  value := G.value
  nonzero z i hi := G.nonzero _ _ (inside r hr hi)
  analytic z i hi := G.analytic _ _ (inside r hr hi)
  transition z i j hi hj := by
    rw [← hr]
    exact G.transition _ _ _ (inside r hr hi) (inside r hr hj)

theorem project_multiplier {Λ : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}
    (h : G.Multiplier Λ B χ) : (project r hr G).Multiplier Λ B χ :=
  fun l hl z i hi => h l hl z i (inside _ hr hi)

end AnalyticFrame
namespace IntegralSection.Chart
attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E)

set_option maxHeartbeats 1650000 in
theorem exists_appell (hc : C.Covers) (hp : H.bundle.picClass.ParallelogramLaw) :
    ∃ (F : AnalyticFrame (fun z => (C.e z).left) H.bundle)
      (D : RealComplexForm (TorusSpace E)) (χ : TorusSpace E → ℂ),
      F.Multiplier (realLattice E Unit) D χ ∧ IsAppellHumbert (L := realLattice E Unit) D χ := by
  let R := (C.marker B).trivial
  have he : R.β.comp R.κ = σ := (C.marker B).restricts
  let T := R.uniformOf R.β C he hc
  let p := (R.π R.β).left ≫ R.p.left
  have hp' : Pic.ParallelogramLaw (A := R.complexFibre R.β) (H.bundle.pull p).picClass := by
    rw [← Pic.pull_picClass,Pic.pull_comp]
    exact Change.symmetric (R.complexChange R.β) (Change.symmetric R.change hp)
  obtain ⟨F,D,χ,hF,hD⟩ := exists_appell_frame T.U _ hp'
  have hq (z : TorusSpace E) : (T.U.expMap z).left ≫ p = (C.e z).left := by
    have h := T.uniform z
    rw [atGeneric_eq,Category.assoc] at h
    exact h
  exact ⟨_,D,χ,AnalyticFrame.project_multiplier p hq F hF,hD⟩

end IntegralSection.Chart
end Colmez.Vacuum
