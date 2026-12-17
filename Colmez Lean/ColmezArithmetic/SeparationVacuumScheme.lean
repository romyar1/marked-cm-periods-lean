import ColmezArithmetic.SeparationVacuumEndomorphism

/-!
# Comparing a pullback on different base schemes

A Picard group identity suffices for a pullback of sections over
different coefficient rings. We use the construction in Axiom Math,
revision c578e9b1, `Lib/Shimura/ThetaGroup.lean`, without imposing
linearity over a common ring.
-/
noncomputable section
open New New.Variety New.LineBundle NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum

theorem exists_lift_between {R S : Type} [CommRing R] [CommRing S]
    {X : Over (Spec (of R))} {Y : Over (Spec (of S))} {I J : Type}
    (L : LineBundle X.left I) (M : LineBundle Y.left J) (f : Y.left ⟶ X.left)
    (he : M.picClass = L.picClass.pull f) :
    ∃ T : L.H0 R → M.H0 S, IsSectionLift M L f T := by
  obtain ⟨u,hu⟩ := picClass_eq_iff.mp he
  choose r hr hmul _ using fun s : L.H0 R =>
    exists_section_mul (𝟙 Y.left) hu.1 ((isSection_val s).pull f) (h_fibre := by simp)
  simp only [Category.comp_id] at hmul
  exact ⟨fun s => ⟨r s,hr s⟩,u,hu,hmul⟩

attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N M : ℕ} {D : PowerBase N} {D' : PowerBase M}
    {E : Type} [Field E] [CMType E]
    {X : PullbackModel E N D.Sections D.J} {Y : PullbackModel E M D'.Sections D'.J}

set_option maxHeartbeats 750000 in
theorem FibreMap.square (i : D.FibreMap X) (j : D'.FibreMap Y)
    {f : D'.A.left ⟶ D.A.left} {T : D.Sections → D'.Sections}
    (hT : IsSectionLift D'.L D.L f T)
    (g : Y.A.left ⟶ X.A.left) (hg : g ≫ i.π.left = j.π.left ≫ f) :
    ∃ (U : X.L.H0 X.O → Y.L.H0 Y.O) (k : Y.O), IsSectionLift Y.L X.L g U ∧
      ∀ p : D.Sections, U (X.sectionOf p) = k • Y.sectionOf (T p) := by
  have he : Y.L.picClass = X.L.picClass.pull g := by
    rw [i.sections.picClass_eq, ← Pic.pull_comp, hg]
    exact (j.sections.comp hT).picClass_eq
  obtain ⟨U,hU⟩ := exists_lift_between X.L Y.L g he
  have hu := hU.comp i.sections
  rw [hg] at hu
  obtain ⟨k,hk⟩ := hu.exists_eq_smul (hasConstFunctions_of_isPullback j.change.isPullback)
    (j.sections.comp hT)
  exact ⟨U,k,hU,hk⟩

end PowerBase
end Colmez.Vacuum
