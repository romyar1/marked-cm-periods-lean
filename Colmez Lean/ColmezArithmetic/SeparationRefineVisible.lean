import ColmezArithmetic.SeparationRefinePeriodic
import ColmezArithmetic.SeparationRefineDescent
import ColmezArithmetic.SeparationIntegralPolarization
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints

/-!
# Detecting an integral theta characteristic on one marked fibre

A periodic analytic frame kills the possible torsion defect of a line
trivialized by doubling. The resulting complex identity descends to the
number ring by the rigidification at the origin.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
namespace Refinement
variable {A : Over (Spec (of ℂ))} [IsAbelianScheme A] {I : Type} (D : LineBundle A.left I)
    {V : Type} [FinComplexSpace V] (U : Uniformisation A V)
    (F : AnalyticFrame (fun z => (U.expMap z).left) D)

theorem zero_of_periodic {n : ℕ} (hd : SmoothOfRelativeDimension n A.hom)
    (per : ∀ (z w : V) (i : I), U.expMap z = U.expMap w →
      LandsIn (U.expMap z).left (D.opens i) → F.value z i = F.value w i)
    (hz : D.picClass.pull ((2 : ℕ) • 𝟙 A).left = 0) : D.picClass = 0 := by
  obtain ⟨hf,he⟩ := finiteEtale_nsmul_of_dimension hd (m := 2) (by norm_num)
  rw [Pic.pull_picClass] at hz
  obtain ⟨u,hu⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero hz
  refine descends _ D hu (double_invariant (Λ := U.lattice) D U.expMap
    (fun z => (U.eq_zero_iff z).symm) U.surjective ?_ F per hu)
  intro z
  have h := (U.immersive z).1
  rw [atGeneric_eq] at h
  exact h


set_option maxHeartbeats 1050000 in
theorem zero_of_projection {L : Type} [Field L] [NumberField L] {n : ℕ}
    {B : HodgeChart L n} {E : Type} [Field E] [CMType E] [WeilData E]
    {H : IntegralSection B.A} {σ : L →+* ℂ} (C : H.Chart σ E) (N : LineBundle B.A.left I)
    (F : AnalyticFrame (fun z => (C.e z).left) N)
    (per : ∀ (z w : TorusSpace E) (i : I), C.e z = C.e w →
      LandsIn (C.e z).left (N.opens i) → F.value z i = F.value w i)
    (h₀ : N.picClass.pull (0 : 𝟙_ (Over (Spec (of (𝓞 L)))) ⟶ B.A).left = 0)
    (hz : N.picClass.pull ((2 : ℕ) • 𝟙 B.A).left = 0)
    (U : Uniformisation A (TorusSpace E)) (p : A.left ⟶ B.A.left)
    (hp : IsPullback p A.hom B.A.hom (specMap (IntegralSection.complexMap σ)))
    (hq : ∀ z, (U.expMap z).left ≫ p = (C.e z).left)
    (hm : ((2 : ℕ) • 𝟙 A).left ≫ p = p ≫ ((2 : ℕ) • 𝟙 B.A).left) :
    N.picClass = 0 := by
  apply Pic.eq_zero_of_pull_abelian_fibre_eq_zero _ (IntegralSection.complexMap_injective σ) B.A hp h₀
  have hd : SmoothOfRelativeDimension n A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback hp B.sm
  let q := fun z => (U.expMap z).left
  let f := ContinuousLinearMap.id ℂ (TorusSpace E)
  let F' := F.pull (q := q) p f hq
  rw [Pic.pull_picClass]
  refine zero_of_periodic _ U F' hd ?_ ?_
  · intro z w i h hw
    have eq : C.e z = C.e w := by
      apply Over.OverMorphism.ext
      rw [← hq,← hq,h]
    have hi : LandsIn (C.e z).left (N.opens i) := by
      rw [← hq]
      exact landsIn_preimage.mp hw
    exact per z w i eq hi
  · rw [← Pic.pull_picClass,← Pic.pull_comp,hm,Pic.pull_comp,hz,map_zero]

end Refinement
namespace IntegralSection.Chart
attribute [local instance] Marker.field Marker.number Marker.Extension.field Marker.Extension.number
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    (C : H.Chart σ E) {I : Type} (D : LineBundle B.A.left I)

set_option maxHeartbeats 1450000 in
theorem zero_of_periodic (hc : C.Covers) (F : AnalyticFrame (fun z => (C.e z).left) D)
    (per : ∀ (z w : TorusSpace E) (i : I), C.e z = C.e w →
      LandsIn (C.e z).left (D.opens i) → F.value z i = F.value w i)
    (h₀ : D.picClass.pull (0 : 𝟙_ (Over (Spec (of (𝓞 L)))) ⟶ B.A).left = 0)
    (hz : D.picClass.pull ((2 : ℕ) • 𝟙 B.A).left = 0) : D.picClass = 0 := by
  let R := (C.marker B).trivial
  have he : R.β.comp R.κ = σ := (C.marker B).restricts
  let T := R.uniformOf R.β C he hc
  let p := (R.π R.β).left ≫ R.p.left
  have hp : IsPullback p (R.complexFibre R.β).hom B.A.hom (specMap (complexMap σ)) := by
    have h := (R.complexChange R.β).isPullback.paste_horiz R.change.isPullback
    rw [R.complex_base R.β he] at h
    exact h
  refine Refinement.zero_of_projection C D F per h₀ hz T.U p hp ?_ ?_
  · intro z
    have h := T.uniform z
    rw [atGeneric_eq,Category.assoc] at h
    exact h
  · unfold p
    rw [← Category.assoc,(R.complexChange R.β).nsmul_id_comp,
      Category.assoc,R.change.nsmul_id_comp,Category.assoc]

end IntegralSection.Chart
end Colmez.Vacuum
