import ColmezArithmetic.SeparationIntegralPrincipal
import ColmezArithmetic.TransferHeight
import ColmezArithmetic.RectInduction

/-!
# The linear vacuum mean conditional on the direct-image degree formula

The height per dimension is deduced from induction of the marked components.
The only extra metric identity in the compatible case is `P.Degree`, the
rank-one formula used in the last paragraph of the manuscript's vacuum lemma.
-/

noncomputable section
open New NumberField SharedLean.CM Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [WeilData s.L] {σ₀ : B.L →+* ℂ} {h : B.Eigenchart}
    (P : s.PrincipalFrames M B g σ₀ h) (A : CMModel (ω.comp j) S)

/-- This version also covers extension of the coefficient field, as in
the tower construction, where the component comparison is transported. -/
theorem mean_eq_of_degree (ht : M.Transfers B A) (hd : P.Degree) :
    Arch.mean P.basisNorm = s.f * (A.C.height / A.n / 2 + log (2 * π) / 4) := by
  have he : Arch.mean P.basisNorm = B.C.height / 2 + B.n / 4 * log (2 * π) :=
    neg_inj.mp hd
  rw [he,ht.per_dimension,s.model_dimension M B]
  ring

/-- The constant in the linear bound depends only on the chosen bottom model. -/
theorem mean_linear_of_transfer (ht : M.Transfers B A) (hd : P.Degree) :
    |Arch.mean P.basisNorm| ≤ s.f * |A.C.height / A.n / 2 + log (2 * π) / 4| := by
  rw [P.mean_eq_of_degree A ht hd,abs_mul,Nat.abs_cast]

theorem mean_linear_of_degree [IsCMField E] (ha : A.Compatible) (hb : B.Compatible)
    (hd : P.Degree) :
    |Arch.mean P.basisNorm| ≤ s.f * |A.C.height / A.n / 2 + log (2 * π) / 4| :=
  P.mean_linear_of_transfer A (compatible_induction ω M B A hb ha) hd

end Colmez.ChosenBottom.Stage.PrincipalFrames
