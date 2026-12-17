import ColmezArithmetic.StageBaseLine
import ColmezArithmetic.SeparationIntegralPrincipal

/-!
# A distinguished integral basis on the extended principal line

One nonzero value of the signed reading suffices to detect scalar
multiples of the pulled-back section.
-/
noncomputable section
open New New.Arakelov New.Space NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage.PrincipalFrames
open Vacuum Vacuum.IntegralSection
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart}
    [Field T] [NumberField T] (κ : B.L →ₐ[ℚ] T) (σ : T →+* ℂ)
    (P : s.PrincipalFrames M B g (σ.comp κ.toRingHom) h)



set_option maxHeartbeats 850000 in
theorem basis_over :
    letI : Algebra B.L T := κ.toAlgebra
    ∃ b : Module.Basis Unit (𝓞 T) ((B.C.extendLine T P.line).H0 (𝓞 T)),
      b () = B.C.extendSection T P.line (P.basis ()) := by
  let : Algebra B.L T := κ.toAlgebra
  let := B.isogeny.action
  obtain ⟨z,hz⟩ := Function.ne_iff.mp P.R.signed.2
  refine B.C.extend_basis T P.line P.basis σ (P.R.chart.e z) (P.R.chart.index z) ?_
  intro he
  apply hz
  change (P.R.chart.frame z).val *
    (P.basis ()).val (P.R.chart.index z) (of ℂ) (P.R.chart.e z).left = 0
  rw [he,mul_zero]

end Colmez.ChosenBottom.Stage.PrincipalFrames
