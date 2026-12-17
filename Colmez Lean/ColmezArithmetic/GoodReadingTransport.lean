import ColmezArithmetic.GoodReadingTriple

/-!
# Transport of a formal scheme point to the complex Lie variables
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    {B : CommRingCat} {A : Over (Spec B)} (b : B ⟶ of (valRingCp p))
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

def complexBase : B ⟶ of ℂ :=
  b ≫ ofHom (valRingCp p).subtype ≫ ofHom ξ.symm.toRingHom

def toComplex : MvPowerSeries T (valRingCp p) →+* MvPowerSeries I ℂ :=
  (MvPowerSeries.map ξ.symm.toRingHom).comp (expand hu)

theorem toComplex_C (r : valRingCp p) :
    toComplex ξ hu (C r) = C (ξ.symm (r : ℂ_[p])) := by
  rw [toComplex,RingHom.comp_apply,expand_apply,seriesToCp,MvPowerSeries.map_C,subst_C,
    MvPowerSeries.map_C]
  rfl

theorem toComplex_comp :
    (MvPowerSeries.map ξ.toRingHom).comp (toComplex ξ hu) = expand hu := by
  apply RingHom.ext
  intro F
  ext i
  simp only [toComplex,RingHom.comp_apply,coeff_map,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,RingEquiv.apply_symm_apply]

def changeToComplex : disc (complexBase b ξ) I ⟶ disc b T :=
  Over.homMk (specMap (toComplex ξ hu)) (by
    change Spec.map _ ≫ Spec.map (b ≫ ofHom (C (σ := T))) =
      Spec.map (complexBase b ξ ≫ ofHom (C (σ := I)))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r => toComplex_C ξ hu (b r)))

variable {b} (t : disc b T ⟶ A)

def transported : disc (complexBase b ξ) I ⟶ A := changeToComplex b ξ hu ≫ t

theorem matched_transport : Matched hu ξ.toRingHom (transported ξ hu t).left t.left := by
  change specMap (MvPowerSeries.map ξ.toRingHom) ≫ specMap (toComplex ξ hu) ≫ t.left =
    specMap (expand hu) ≫ t.left
  have he : specMap (MvPowerSeries.map ξ.toRingHom) ≫ specMap (toComplex ξ hu) =
      specMap (expand hu) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (toComplex_comp ξ hu))
  rw [← Category.assoc,he]

end Colmez.Local.FrameReading
