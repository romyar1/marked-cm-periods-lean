import ColmezArithmetic.StageRational

/-!
# Changing the model of the upper integral

All kernel representations at the original complex embedding use the
CM model only through the tuple of tangent directions. The same
external tensor can therefore be used after a field extension.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ c)
    (B' : CMModel (ω.comp M.ι) (s.field.induce S)) (g' : B'.Fock)
    (σ' : B'.L →+* ℂ) (hd : s.direction M B' g' σ' = s.direction M B g σ₀)

include hd in
theorem kernels_baseChange :
    s.upperKernels hx l (s.levels hx l hc) (s.branch hx l hc) (s.characters hx l hc).u M B' g' σ' =
    s.upperKernels hx l (s.levels hx l hc) (s.branch hx l hc) (s.characters hx l hc).u M B g σ₀ := by
  funext r
  simp only [upperKernels,hd]

attribute [local instance] UpperTensor.external

def rebaseTensor : s.Tensor hx l hc M B' g' σ' c where
  Z := t.Z
  ψ := t.ψ
  δ := t.δ
  fixed := by
    rw [s.kernels_baseChange hx l hc M B g σ₀ B' g' σ' hd]
    exact t.fixed
  coefficients := t.coefficients

set_option maxHeartbeats 800000 in
theorem integral_baseChange (φ : s.Source hx l hc) :
    s.integral hx l hc M B g σ₀ c t φ =
    s.integral hx l hc M B' g' σ' c (s.rebaseTensor hx l hc M B g σ₀ c t B' g' σ' hd) φ := by
  rw [integral, integral, upperMap_apply, upperMap_apply]
  funext p
  simp only [upperImage, rebaseTensor, s.kernels_baseChange hx l hc M B g σ₀ B' g' σ' hd]
  rfl

end Colmez.ChosenBottom.Stage
