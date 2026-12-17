import ColmezArithmetic.Betti
import SharedLean.CM.BettiLattice
import Lib.CM.Colmez.PeriodAction

/-!
# The CM action on the actual lattice of complex periods

Lift an integral endomorphism through the universal property of the
uniformizing family. Its linear lift is diagonal since the inverse
Jacobian and the tangent action are diagonal in these coordinates.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM NumberField
open scoped Classical
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)

/-- The chosen chart is an eigenchart for the full CM action. -/
def Eigenchart : Prop :=
  ∀ (a : 𝓞 E) (i j : Fin B.n), i ≠ j → B.isogeny.m a i j = 0

omit [IsCMField E] in
theorem diagonal_action (h : B.Eigenchart) (σ : B.L →+* ℂ) (a : 𝓞 E) :
    (B.isogeny.m a).map σ = Matrix.diagonal (fun i => B.labelAt σ i a) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.map_apply, B.isogeny.label, Matrix.diagonal_apply_eq]
    rfl
  rw [Matrix.map_apply, h a i j hij, map_zero, Matrix.diagonal_apply_ne _ hij]

set_option maxHeartbeats 900000 in
omit [IsCMField E] in
theorem stable_periods (h : B.Eigenchart) (σ : B.L →+* ℂ)
    (e : (Fin B.n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.C.A))
    (Λ : Submodule ℤ (Fin B.n → ℂ))
    (he : IsPeriodDatumOn B.C.A B.C.z σ e Λ (Matrix.diagonal (B.C.t σ)) (B.C.κ σ)) :
    StablePeriods (B.labelAt σ) Λ := by
  let := B.isogeny.action
  obtain ⟨_,hker,_,hh,_,_,hd,_,hu⟩ := he
  intro a v hv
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
  have hv' := hr v
  rw [hR,(hker v).mpr hv,smul_zero] at hv'
  apply (hker _).mp
  rw [← hv']
  congr 1
  funext i
  rw [Matrix.mulVec_diagonal]

end Colmez.CMModel
