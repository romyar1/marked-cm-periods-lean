import Lib.CM.Colmez.TangentTransport
import Lib.CM.Colmez.HodgeDualPair

/-!
# Tangent entries of maps between two diagonal period charts

Source and target may have different dimensions. We apply the derivative
chain rule to one input axis and read one output coordinate. No assumption
of diagonality or invertibility of the map is needed.
-/

noncomputable section
namespace Colmez.Rect

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1100000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {K : Type} [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    {VA : A.left.Opens} {zA : ι → Γ(A.left,VA)}
    {VB : B.left.Opens} {zB : κ → Γ(B.left,VB)}
    {σ : K →+* ℂ} {eA : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {eB : (κ → ℂ) →+ (Over.mk (complexBase σ) ⟶ B)}
    {ΛA : Submodule ℤ (ι → ℂ)} {ΛB : Submodule ℤ (κ → ℂ)}
    {a : ι → ℂ} {b : κ → ℂ} {k l : ℝ}
    {Θ : ∀ σ : K →+* ℂ, (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B)}
    {T : (ι → K) →ₗ[K] (κ → K)}

private theorem solve_diagonal (f : (κ → ℂ) → ℂ) (j : κ)
    (hb : ∀ j, b j ≠ 0) (h : ∀ v, fderiv ℂ f 0 ((Matrix.diagonal b).mulVec v) = v j) :
    DifferentiableAt ℂ f 0 ∧ ∀ w, fderiv ℂ f 0 w = w j / b j := by
  refine ⟨?_,fun w => ?_⟩
  · by_contra hn
    have he := h (fun _ => 1)
    rw [fderiv_zero_of_not_differentiableAt hn] at he
    exact zero_ne_one he
  · have e : (Matrix.diagonal b).mulVec (fun i => w i / b i) = w := by
      funext i
      rw [Matrix.mulVec_diagonal,mul_div_cancel₀ _ (hb i)]
    have he := h (fun i => w i / b i)
    rwa [e] at he

/-- The entry of a complex lift is determined by the algebraic tangent map
and the period scalars on its source and target. -/
theorem tangent_entry (hΘ : IsTangentTransport zA zB Θ T)
    (ha : IsPeriodDatumOn A zA σ eA ΛA (Matrix.diagonal a) k)
    (hb : IsPeriodDatumOn B zB σ eB ΛB (Matrix.diagonal b) l)
    (hne : ∀ j, b j ≠ 0)
    (F : (ι → ℂ) →L[ℂ] (κ → ℂ)) (hF : ∀ v, eB (F v) = Θ σ (eA v))
    (i : ι) (j : κ) :
    b j * σ (T (Pi.single i 1) j) = F (Pi.single i 1) j * a i := by
  obtain ⟨_,_,_,holA,_,_,derA,_,_⟩ := ha
  obtain ⟨_,_,_,_,_,_,derB,_,_⟩ := hb
  let f (v) := PointFn.ofSection (zB j) (of ℂ) (eB v).left
  obtain ⟨hf,df⟩ := solve_diagonal f j hne (fun v => derB v j)
  have eq := congrFun (hΘ.chain σ eA (holA 0) ((Matrix.diagonal a).mulVec (Pi.single i 1))) j
  have e : (fun v => PointFn.ofSection (zB j) (of ℂ) (Θ σ (eA v)).left) = f ∘ F := by
    funext v
    simp only [Function.comp_apply,f,hF]
  have hf' : DifferentiableAt ℂ f (F 0) := (map_zero F).symm ▸ hf
  have init : (Matrix.diagonal a).mulVec (Pi.single i 1) = a i • Pi.single i 1 := by
    funext x
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases h : x = i
    · subst x
      rfl
    · simp [Pi.single_eq_of_ne h]
  have he' : (fun k => fderiv ℂ (fun v => PointFn.ofSection (zA k) (of ℂ) (eA v).left) 0
      ((Matrix.diagonal a).mulVec (Pi.single i 1))) = Pi.single i 1 :=
    funext (derA (Pi.single i 1))
  rw [e,fderiv_comp 0 hf' F.differentiableAt,F.fderiv,map_zero,ContinuousLinearMap.comp_apply,
    df,he',init,map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single_one] at eq
  change a i * F (Pi.single i 1) j / b j = σ (T (Pi.single i 1) j) at eq
  exact (mul_comm _ _).trans (((div_eq_iff (hne j)).mp eq).symm.trans (mul_comm _ _))

end Colmez.Rect
