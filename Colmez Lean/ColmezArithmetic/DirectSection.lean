import ColmezArithmetic.DirectKernels
import ColmezArithmetic.StagePolarizedModel

/-! # Preserving component transport through the frame and jet comparisons -/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    [W : WeilData s.L] [Fact l.N.Prime] (hf : a.FillingRoom x)


set_option maxHeartbeats 1600000 in
theorem transferred_section (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (ha : ArchSize a.Q x)
    (A₀ : CMModel (ω.comp j) S) (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (hB : B.Eigenchart) (P : s.PrincipalFrames M B g σ hB)
    (htf : M.Transfers B A₀) (hdeg : P.Control) (hP : P.RigidOpen) :
    s.TransferredSection hx l hc M D₀ (s.action hx l hc) A₀ ha hf := by
  let J := s.pairFrames hx l hc hf M B g σ
  have hr := s.jetCover_of_frames hx l hc M B g σ _ hj (P.frameCover hP hdeg)
  let c := s.tensorPowers (P.coefficient σ)
  obtain ⟨T₀,w,hw,hpair,he⟩ := s.frame_tensor hx l hc hf M B g σ hB P J
  have hg := s.derivatives_of_section l M B g σ (P.coefficient σ)
    (s.section_of_pullback l M B g σ (P.coefficient σ) (P.terminalPullback_of_rigid l hj hP))
  have ht : s.TerminalEntries hx l hc M B g σ c := by
    intro ι
    let : PadicPlace l.N := ⟨complexToCp ι⟩
    exact s.poles_of_derivatives hx l hc ι M B g σ (P.coefficient σ) (hg ι)
  have hd := s.direct_of_entries hx l hc M B g σ c T₀ w ha hw he ht
  exact ⟨B,g,σ,P.coefficient,T₀,htf,P.level_one hdeg,
    s.row_of_pairs hx l hc hf M B g σ ha c T₀ hpair,
    s.integer_of_cover hx l hc M D₀ B g σ (P.coefficient σ) T₀
      (s.jointVectors hx l hc) w ha hw he hd hr⟩

end Stage
end Colmez.ChosenBottom
