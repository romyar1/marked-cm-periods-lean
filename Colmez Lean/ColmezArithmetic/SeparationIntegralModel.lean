import ColmezArithmetic.PeriodLattice
import ColmezArithmetic.DiagonalPeriods

/-!
# The exponential of the given CM model

Use the first member of the paired Hodge uniformization. Its inverse
Jacobian detects all tangent vectors. The computation with the lifted
action in `CMModel.stable_periods` gives the action on the exponential
itself before passing to the kernel.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM NumberField
open scoped Classical
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)
    (h : B.Eigenchart) (σ : B.L →+* ℂ)

set_option maxHeartbeats 900000 in
omit [IsCMField E] in
theorem period_action (h : B.Eigenchart)
    (e : (Fin B.n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.C.A))
    (Λ : Submodule ℤ (Fin B.n → ℂ))
    (he : IsPeriodDatumOn B.C.A B.C.z σ e Λ (Matrix.diagonal (B.C.t σ)) (B.C.κ σ)) :
    let _ := B.isogeny.action
    ∀ (a : 𝓞 E) v, e ((Matrix.diagonal fun i => σ (B.φ (B.τ i a))).mulVec v) = a • e v := by
  let := B.isogeny.action
  obtain ⟨_,_,_,hh,_,_,hd,_,hu⟩ := he
  intro _ a v
  let γ := AddMonoidHom.mk' (fun w => a • e w) fun u w => by rw [map_add,smul_add]
  have hγ : HolomorphicAt (fun w => (γ w).left) 0 := by
    change HolomorphicAt (fun w => (a • e w).left) 0
    rw [show (fun w => (a • e w).left) = (fun w => (e w).left ≫ (a • 𝟙 B.C.A).left) from
      funext fun w => by rw [smul_eq_comp_smul_id]; rfl]
    exact (hh 0).comp_hom (a • 𝟙 B.C.A).left
  obtain ⟨F,hF⟩ := hu γ hγ
  let R := LinearMap.toMatrix' F.toLinearMap
  have hr (w : Fin B.n → ℂ) : e (R.mulVec w) = a • e w := by
    rw [show R.mulVec w = F w from LinearMap.toMatrix'_mulVec _ _]
    exact hF w
  have hm := mul_eq_mul_of_equivariant B.isogeny.hC σ e (hh 0) (B.C.det σ) hd a R hr
  rw [B.diagonal_action h] at hm
  have hR : R = Matrix.diagonal (fun i => B.labelAt σ i a) := by
    ext i j
    have h₀ := congrFun (congrFun hm i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h₀
    apply mul_right_cancel₀ (B.C.regular σ j)
    rw [h₀]
    by_cases hij : i = j
    · subst j
      rw [mul_comm]
    simp only [Matrix.diagonal_apply_ne _ hij, mul_zero, zero_mul]
  rw [hR] at hr
  exact hr v

omit [IsCMField E] in
theorem period_immersion
    (e : (Fin B.n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.C.A))
    (Λ : Submodule ℤ (Fin B.n → ℂ))
    (he : IsPeriodDatumOn B.C.A B.C.z σ e Λ (Matrix.diagonal (B.C.t σ)) (B.C.κ σ)) :
    IsHolomorphicImmersionAt (fun w => (e w).left) 0 := by
  obtain ⟨_,_,_,hh,_,_,hd,_⟩ := he
  refine ⟨hh 0,fun v hv => ?_⟩
  have hin : LandsIn (e 0).left B.C.V := by
    rw [map_zero]
    exact B.C.chart.zero_landsIn (φ := ofHom σ) (by simp [complexBase,genericBase])
  let w := fun i => v i / B.C.t σ i
  have hw : (Matrix.diagonal (B.C.t σ)).mulVec w = v := by
    funext i
    rw [Matrix.mulVec_diagonal]
    exact mul_div_cancel₀ _ (B.C.regular σ i)
  have hw' : w = 0 := by
    funext i
    have hi := hd w i
    rw [hw] at hi
    exact hi.symm.trans (isFirstOrderConst_iff.mp hv _ (B.C.z i) hin)
  rw [← hw,hw',Matrix.mulVec_zero]

include h in
omit [IsCMField E] in
theorem exists_exponential :
    let _ := B.isogeny.action
    ∃ (Λ : Submodule ℤ (Fin B.n → ℂ))
      (U : CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σ Λ),
      IsPeriodDatumOn B.C.A B.C.z σ U.u Λ (Matrix.diagonal (B.C.t σ)) (B.C.κ σ) := by
  let := B.isogeny.action
  obtain ⟨e,_,Λ,hd,hz,he,_⟩ := B.pair σ
  obtain ⟨_,hk,hs,hh,_,_,_,_,hu⟩ := id he
  exact ⟨Λ,⟨e,hk,hs,hh,B.period_immersion σ e Λ he,hu,B.period_action σ h e Λ he⟩,he⟩

def expLattice := (B.exists_exponential h σ).choose

def exponential :
    let _ := B.isogeny.action
    CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σ (B.expLattice h σ) :=
  (B.exists_exponential h σ).choose_spec.choose

omit [IsCMField E] in
theorem exponential_datum :
    let _ := B.isogeny.action
    IsPeriodDatumOn B.C.A B.C.z σ (B.exponential h σ).u (B.expLattice h σ)
      (Matrix.diagonal (B.C.t σ)) (B.C.κ σ) :=
  (B.exists_exponential h σ).choose_spec.choose_spec

end Colmez.CMModel
