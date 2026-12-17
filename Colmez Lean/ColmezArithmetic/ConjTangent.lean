import Lib.CM.Colmez.HodgeDualPair

/-!
# The derivative of the conjugate polarization on the integral Lie chart
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical

variable {n : ℕ}

private theorem inverse_derivative (f : (Fin n → ℂ) → ℂ) (i : Fin n)
    {t : Fin n → ℂ} (ht : ∀ k, t k ≠ 0)
    (h : ∀ w, fderiv ℂ f 0 ((Matrix.diagonal t).mulVec w) = w i) :
    DifferentiableAt ℂ f 0 ∧ ∀ x, fderiv ℂ f 0 x = x i / t i := by
  refine ⟨?_,fun x => ?_⟩
  · by_contra hh
    have he := h (fun _ => 1)
    rw [fderiv_zero_of_not_differentiableAt hh] at he
    exact zero_ne_one he
  · have he := h (fun k => x k / t k)
    have mul : (Matrix.diagonal t).mulVec (fun k => x k / t k) = x := by
      funext k
      rw [Matrix.mulVec_diagonal,mul_div_cancel₀ _ (ht k)]
    rwa [mul] at he

/-- A common set of algebraic differentials fixes the matrix of the
transported polarization, in both magnitude and phase. -/
theorem tangent_relation {K : Type} [Field K] {σ : K →+* ℂ}
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] {X : A.left.Opens}
    {z : Fin n → Γ(A.left,X)} {u v : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {Λ Δ : Submodule ℤ (Fin n → ℂ)} {s t : Fin n → ℂ} {a b : ℝ}
    (hu : IsPeriodDatumOn A z σ u Λ (Matrix.diagonal s) a)
    (hv : IsPeriodDatumOn A z σ v Δ (Matrix.diagonal t) b)
    (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (R : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {d : ℕ}
    (comp : ∀ x, v (R x) = -(d • u x)) (x : Fin n → ℂ) (i : Fin n) :
    R x i = -(d : ℂ) * (t i / s i) * x i := by
  obtain ⟨_,_,_,_,_,_,hd,_,_⟩ := hu
  obtain ⟨_,_,_,_,_,_,hd',_,_⟩ := hv
  let f (w) := PointFn.ofSection (z i) (of ℂ) (u w).left
  let g (w) := PointFn.ofSection (z i) (of ℂ) (v w).left
  obtain ⟨hf,df⟩ := inverse_derivative f i hs (fun w => hd w i)
  obtain ⟨hg,dg⟩ := inverse_derivative g i ht (fun w => hd' w i)
  let D : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := -(d • ContinuousLinearMap.id ℂ _)
  have hD (y : Fin n → ℂ) : D y = -(d • y) := rfl
  have e : g ∘ R = f ∘ D := by
    funext y
    simp only [Function.comp_apply,f,g,hD,comp,map_neg,map_nsmul]
  have hf' : DifferentiableAt ℂ f (D 0) := (map_zero D).symm ▸ hf
  have hg' : DifferentiableAt ℂ g (R 0) := (map_zero R).symm ▸ hg
  have eq := congrArg (fun F => fderiv ℂ F 0 x) e
  dsimp only at eq
  rw [fderiv_comp 0 hg' R.differentiableAt,fderiv_comp 0 hf' D.differentiableAt,
    D.fderiv,R.fderiv,map_zero,map_zero,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,dg,df,hD,Pi.neg_apply,Pi.smul_apply,nsmul_eq_mul] at eq
  rw [div_eq_iff (ht i)] at eq
  rw [eq]
  ring

end Colmez.Vacuum.IdealPeriods
