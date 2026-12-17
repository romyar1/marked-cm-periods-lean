import ColmezArithmetic.StageBaseModel
import ColmezArithmetic.SeparationIntegralModel

/-!
# Uniqueness of the exponential in fixed period coordinates

The universal property gives a linear transition. The inverse Jacobian
of both maps is the same diagonal matrix. It follows that the transition
is the identity, including its complex phase.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.HodgeChart
variable {L : Type} [Field L] [NumberField L] {n : ℕ} (C : HodgeChart L n) (σ : L →+* ℂ)

set_option maxHeartbeats 850000 in
theorem period_unique {e f : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ C.A)}
    {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    (he : IsPeriodDatumOn C.A C.z σ e Λ (Matrix.diagonal (C.t σ)) (C.κ σ))
    (hf : IsPeriodDatumOn C.A C.z σ f Λ' (Matrix.diagonal (C.t σ)) (C.κ σ)) :
    e = f := by
  obtain ⟨_,_,_,hh,_,_,hd,_,hu⟩ := he
  obtain ⟨_,_,_,hh',_,_,hd',_⟩ := hf
  obtain ⟨R,hR⟩ := hu f (hh' 0)
  have hsum (v : Fin n → ℂ) :
      (Matrix.diagonal (C.t σ)).mulVec (fun i => v i / C.t σ i) = v := by
    funext i
    rw [Matrix.mulVec_diagonal,mul_div_cancel₀ _ (C.regular σ i)]
  have h0 : LandsIn (e 0).left C.V := by
    rw [map_zero]
    exact C.chart.zero_landsIn (φ := ofHom σ) (by simp [complexBase,genericBase])
  apply AddMonoidHom.ext
  intro v
  have hv : R v = v := by
    funext i
    let g := fun w => PointFn.ofSection (C.z i) (of ℂ) (e w).left
    have hdiff : DifferentiableAt ℂ g (R 0) := by
      rw [map_zero]
      exact (hh 0 (PointFn.isRegularOn_ofSection (C.z i)) h0).2.differentiableAt
    have hcomp : (fun w => PointFn.ofSection (C.z i) (of ℂ) (f w).left) = g ∘ R := by
      funext w
      rw [← hR]
      rfl
    have h1 := hd (fun j => R v j / C.t σ j) i
    have h2 := hd' (fun j => v j / C.t σ j) i
    rw [hsum] at h1
    rw [hsum,hcomp,fderiv_comp 0 hdiff R.differentiableAt,R.fderiv,map_zero,
      ContinuousLinearMap.comp_apply] at h2
    exact (div_left_inj₀ (C.regular σ i)).mp (h1.symm.trans h2)
  exact (congrArg e hv.symm).trans (hR v)

end Colmez.HodgeChart
