import ColmezArithmetic.SeparationIntegralDensity

/-!
# Descent of a frame through a complex étale isogeny

The fibre product is smooth over the complex numbers. Equality there
can therefore be checked on the complex points. This supplies the
ring-valued condition in faithfully flat descent.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped Classical
namespace Colmez.Vacuum.Refinement
variable {X : Scheme.{0}}

theorem separating (π : X ⟶ Spec (of ℂ)) [Smooth π] :
    IsSeparatingFamily (fun x : {x : Spec (of ℂ) ⟶ X // x ≫ π = 𝟙 _} => x.val) := by
  refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian π,?_⟩
  have hb : IsDenseFamily (fun _ : Unit => 𝟙 (Spec (of ℂ))) := by
    rw [IsDenseFamily,DenseRange,dense_iff_closure_eq]
    exact Set.eq_univ_of_forall fun x => subset_closure ⟨(),Subsingleton.elim _ x⟩
  exact hb.of_fibres π fun _ y hy => ⟨⟨y,hy⟩,rfl⟩

variable {A : Over (Spec (of ℂ))} [IsAbelianScheme A]
    (f : A ⟶ A) [IsIsogeny f] [Etale f.left]
    {I : Type} (D : LineBundle A.left I) {u : I → PointFn A.left}

set_option maxHeartbeats 1050000 in
theorem descends (hu : (D.pull f.left).IsFrame u)
    (hinv : ∀ (i : I) (v w : ComplexPoint A), v ≫ f = w ≫ f →
      LandsIn (v ≫ f).left (D.opens i) → u i (of ℂ) v.left = u i (of ℂ) w.left) :
    D.picClass = 0 := by
  let p := pullback.fst f.left f.left
  let q := pullback.snd f.left f.left
  have eq : p ≫ f.left = q ≫ f.left := pullback.condition
  have ep : p ≫ A.hom = q ≫ A.hom := by
    rw [← Over.w f,← Category.assoc,← Category.assoc,eq]
  have sep := separating (p ≫ A.hom)
  obtain ⟨w,hw⟩ := LineBundle.exists_isFrame_of_fpqc f.left hu fun i T t t' he hi => by
    let π := pullback.lift t t' he
    have hp := (hu.1.1 i).pull p
    have hq := (hu.1.1 i).pull q
    have eop : p ⁻¹ᵁ (D.pull f.left).opens i = q ⁻¹ᵁ (D.pull f.left).opens i := by
      change p ⁻¹ᵁ f.left ⁻¹ᵁ D.opens i = q ⁻¹ᵁ f.left ⁻¹ᵁ D.opens i
      rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,eq]
    rw [← eop] at hq
    have hl : LandsIn π (p ⁻¹ᵁ (D.pull f.left).opens i) := by
      rw [landsIn_preimage,show π ≫ p = t from pullback.lift_fst ..]
      exact hi
    have hh := sep.pointFn_ext hp hq (fun z hz => ?_) T π hl
    · change u i T (π ≫ p) = u i T (π ≫ q) at hh
      rwa [show π ≫ p = t from pullback.lift_fst ..,show π ≫ q = t' from pullback.lift_snd ..] at hh
    · let v : ComplexPoint A := Over.homMk (z.val ≫ p) (by rw [Category.assoc]; exact z.property)
      let w : ComplexPoint A := Over.homMk (z.val ≫ q) (by rw [Category.assoc,← ep]; exact z.property)
      refine hinv i v w (Over.OverMorphism.ext ?_) ?_
      · change (z.val ≫ p) ≫ f.left = (z.val ≫ q) ≫ f.left
        rw [Category.assoc,Category.assoc,eq]
      · rw [landsIn_preimage] at hz
        exact hz
  have one : (LineBundle.one : LineBundle A.left Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame,LineBundle.IsSection,PointFn.IsRegularOn]
  rw [← LineBundle.picClass_one]
  exact LineBundle.picClass_eq_iff.mpr ⟨_,hw.mul one.inv⟩

end Colmez.Vacuum.Refinement
