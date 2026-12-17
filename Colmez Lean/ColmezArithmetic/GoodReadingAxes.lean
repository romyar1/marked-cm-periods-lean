import ColmezArithmetic.GoodReadingBasis

/-!
# Taylor comparison with arbitrary decidable equality on the axes
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  TrivSqZeroExt SeriesPoint
open scoped Classical

variable {I P : Type} [Fintype I] [Fintype P]
    {S : Scheme.{0}} {s : Spec (of ℂ) ⟶ S} {A : Over S} [IsAbelianScheme A] {d : ℕ}
    (e : (P → ℂ) →+ (Over.mk s ⟶ A)) (E : (I → ℂ) →ₗ[ℂ] (P → ℂ))
    (q : Spec (of (MvPowerSeries I ℂ)) ⟶ A.left) {W : A.left.Opens}


omit [Fintype I] in
private theorem same_axis (a b : DecidableEq I) (i : I) :
    @Pi.single I (fun _ => ℂ) _ a i 1 = @Pi.single I (fun _ => ℂ) _ b i 1 := by
  rw [Subsingleton.elim a b]

theorem taylor_of_axes [dI : DecidableEq I]
    (hd : SmoothOfRelativeDimension d A.hom)
    (he : HolomorphicAt (fun w => (e w).left) 0)
    (hbase : q ≫ A.hom = specMap C ≫ s)
    (hdouble : specMap (rescale (fun _ => (2 : ℂ))) ≫ q = q ≫ (2 • 𝟙 A).left)
    (hW : IsAffineOpen W) (h₀ : LandsIn (e 0).left W) (hq : LandsIn q W)
    (hcenter : specMap constantCoeff ≫ q = (e 0).left)
    (hjet : ∀ i, IsJet (fun w => (e w).left) 0 (LinearMap.applyₗ (E (Pi.single i 1)))
      (specMap (SeriesPoint.jet (RingHom.id ℂ) (Pi.single i 1)) ≫ q))
    (v : I → ℂ) :
    IsTaylorArc (fun z : ℂ => (e (z • E v)).left) (specMap (rayMap v) ≫ q) := by
  refine taylor_of_basis e E q hd he hbase hdouble hW h₀ hq hcenter ?_ v
  intro i
  have hi := hjet i
  rw [same_axis dI (Classical.typeDecidableEq I) i] at hi
  exact hi

end Colmez.Local.FrameReading
