import ColmezArithmetic.SeparationVacuumGeometricStage
import ColmezArithmetic.SeparationVacuumRosati

/-!
# Construction of the similitude square on a polarized CM model

Both power bundles are the prescribed multiplication pullbacks of
one symmetric class, after passing to the comparison field. The CM
action is adjoint to conjugation. We deduce the necessary identity
of Picard classes for the similitude from these properties.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ) {F G : Series E}

theorem square_of_rosati (a : Similitude E) (X : C.ReadingAt ρ C' s t F G 1)
    (Y : C.ReadingAt ρ C' s t F G a.b) [ModuleObj (𝓞 E) Y.D.A]
    (m : Y.D.A.left ⟶ X.D.A.left)
    (c : Pic Y.D.A.left) (hc : c.ParallelogramLaw)
    (h₁ : X.D.L.picClass.pull m = c.pull ((2 : ℕ) • 𝟙 Y.D.A).left)
    (h₂ : Y.D.L.picClass = c.pull ((2 * a.b) • 𝟙 Y.D.A).left)
    (hr : ∀ x y : Y.D.A ⟶ Y.D.A, c.pairing (a.a • x) y = c.pairing x (star a.a • y))
    (hu : X.b.Realizes Y.b ((a.a • 𝟙 Y.D.A).left ≫ m) a.a)
    (hv : X.b'.Realizes Y.b' ((a.a • 𝟙 Y.D.A).left ≫ m) a.a) :
    C.SimilitudeSquare ρ C' s t a X Y := by
  refine ⟨_,?_,hu,hv⟩
  rw [Pic.pull_comp,h₁,h₂,rosati_pull a hc hr]

end IntegralSection.Chart
end Colmez.Vacuum
