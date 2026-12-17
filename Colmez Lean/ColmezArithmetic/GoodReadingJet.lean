import ColmezArithmetic.GoodReadingTransport
import ColmezArithmetic.GoodPointTangent

/-!
# The tangent vector of a transported formal point
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint Tate.FormalInverse
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

def complexScalar : valRingCp p →+* ℂ :=
  ξ.symm.toRingHom.comp (valRingCp p).subtype

theorem jet_toComplex (v : I → ℂ) :
    (jet (RingHom.id ℂ) v).comp (toComplex ξ hu) =
      jet (complexScalar ξ) ((jac u).map ξ.symm.toRingHom *ᵥ v) := by
  apply RingHom.ext
  intro F
  rw [RingHom.comp_apply,toComplex,RingHom.comp_apply,expand_apply,seriesToCp]
  apply TrivSqZeroExt.ext
  · simp [jet_apply,origin_subst _ hu,complexScalar]
  rw [jet_apply,jet_apply,jetVal_snd,jetVal_snd]
  simp only [RingHom.id_apply,← map_pderiv,constantCoeff_map,
    pderiv_subst (hasSubst_of_constantCoeff_zero hu),map_sum,map_mul,origin_subst _ hu,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.map_apply,jac_apply,← coeff_zero_eq_constantCoeff_apply (pderiv i (u t)),coeff_pderiv]
  simp [complexScalar,mul_assoc]

variable {B : CommRingCat} {A : Over (Spec B)} {b : B ⟶ of (valRingCp p)}
    (t : disc b T ⟶ A)

theorem transported_jet (v : I → ℂ) :
    specMap (jet (RingHom.id ℂ) v) ≫ (transported ξ hu t).left =
      (jetPoint b (complexScalar ξ) ((jac u).map ξ.symm.toRingHom *ᵥ v) ≫ t).left := by
  change specMap _ ≫ specMap (toComplex ξ hu) ≫ t.left = specMap (SeriesPoint.jet (complexScalar ξ) ((jac u).map ξ.symm.toRingHom *ᵥ v)) ≫ t.left
  rw [← Category.assoc]
  apply congrArg (fun g => g ≫ t.left)
  exact ((Spec.map_comp (ofHom (toComplex ξ hu)) (ofHom (jet (RingHom.id ℂ) v))).symm).trans
    (congrArg (fun g => specMap g) (jet_toComplex ξ hu v))

end Colmez.Local.FrameReading
