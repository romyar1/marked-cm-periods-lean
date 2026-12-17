import ColmezArithmetic.StageIntegralRead
import ColmezArithmetic.StagePairFrame

/-!
# Stage construction from principal frames and paired lattice data

The integral tensor and its coefficients are constructed before either
finite calculation. The canonical tensor in both conditions below is
the very same tensor as in the comparison with the lower lift.
-/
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
    [WeilData s.L] [Fact l.N.Prime] (hf : a.FillingRoom x)

set_option maxHeartbeats 1550000 in
def FrameModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (P : s.PrincipalFrames M B g σ hB)
      (J : s.PairFrames hx l hc hf M B g σ),
    P.Control ∧
    let c := s.tensorPowers (P.coefficient σ)
    let h := s.frame_tensor hx l hc hf M B g σ hB P J
    s.DirectIntegral hx l hc M B g σ h.choose_spec.choose
        (s.selectedVacua hx l hc c (s.jointVectors hx l hc)) ∧
      s.ReadExtension hx l hc M D₀ B g σ (P.coefficient σ)
        (s.integral hx l hc M B g σ c h.choose)

set_option maxHeartbeats 1700000 in
theorem integer_of_frame (ha : ArchSize a.Q x) (h : s.FrameModel hx l hc M D₀ hf) :
    s.IntegerModel hx l hc M D₀ (s.action hx l hc) ha hf := by
  obtain ⟨B,g,σ,hB,P,J,hdeg,hw,hr⟩ := h
  let c := s.tensorPowers (P.coefficient σ)
  let ht := s.frame_tensor hx l hc hf M B g σ hB P J
  have hp := ht.choose_spec.choose_spec
  exact ⟨B,g,σ,P.coefficient,ht.choose,P.level_one hdeg,
    s.row_of_pairs hx l hc hf M B g σ ha c ht.choose hp.2.1,
    s.integer_of_read hx l hc M D₀ B g σ (P.coefficient σ) c ht.choose ht.choose_spec.choose
      (s.selectedVacua hx l hc c (s.jointVectors hx l hc)) ha hp.2.2 hw hr⟩

end Stage

def FrameModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (hf : a.FillingRoom x) (s : a.Stage x) (l : s.Levels)
    (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    letI : Fact l.N.Prime := ⟨l.terminal.prime⟩
    s.FrameModel hx l hc M (a.imageBudget a.charges) hf

theorem integers_of_frames (hm : FrameModels (ω := ω) (j := j) (τ := τ) a) :
    IntegerModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [hm] with x h hx hc ha hf s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  exact s.integer_of_frame hx l hc M (a.imageBudget a.charges) hf ha (h hx hc hf s l M)

end Colmez.ChosenBottom
