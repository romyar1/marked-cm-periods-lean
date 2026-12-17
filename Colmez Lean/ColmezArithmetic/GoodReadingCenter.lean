import ColmezArithmetic.GoodReadingJet

/-!
# Base and origin of the transported power series point
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    {B : CommRingCat} {A : Over (Spec B)} {b : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

theorem complex_constant :
    (constantCoeff (σ := I)).comp (toComplex ξ hu) =
      (complexScalar ξ).comp constantCoeff := by
  apply RingHom.ext
  intro F
  simp [toComplex,expand_apply,seriesToCp,origin_subst _ hu,complexScalar]

def scalarPoint (b : B ⟶ of (valRingCp p)) :
    Over.mk (Spec.map (complexBase b ξ)) ⟶ Over.mk (Spec.map b) :=
  Over.homMk (specMap (complexScalar ξ)) (by
    change Spec.map _ ≫ Spec.map b = Spec.map (complexBase b ξ)
    rw [← Spec.map_comp]
    rfl)

theorem center_change :
    origin (complexBase b ξ) I ≫ changeToComplex b ξ hu = scalarPoint ξ b ≫ origin b T := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (complex_constant ξ hu))

variable (t : disc b T ⟶ A) {s : Spec (of ℂ) ⟶ Spec B}

theorem transported_base (hs : Spec.map (complexBase b ξ) = s) :
    (transported ξ hu t).left ≫ A.hom = specMap C ≫ s := by
  rw [Over.w,← hs]
  exact Spec.map_comp (complexBase b ξ) (ofHom C)

theorem transported_center [AddObj A] (ht : Based t) (hs : Spec.map (complexBase b ξ) = s) :
    specMap constantCoeff ≫ (transported ξ hu t).left = (0 : Over.mk s ⟶ A).left := by
  subst s
  change (origin (complexBase b ξ) I ≫ changeToComplex b ξ hu ≫ t).left = _
  have ht' : origin b T ≫ t = 0 := ht
  rw [← Category.assoc,center_change,Category.assoc,ht',comp_zero]

end Colmez.Local.FrameReading
