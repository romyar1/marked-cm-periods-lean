import ColmezArithmetic.StageFrameModel
import ColmezArithmetic.StagePoleIntegral

/-!
# Comparison from individual vacuum jets at the terminal prime

The weighting of the auxiliary translations and the entire sum over
classes are internal to the construction. The input here is an
estimate for a single entry on a translated vacuum at integral points.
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
def EntryModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (P : s.PrincipalFrames M B g σ hB)
      (J : s.PairFrames hx l hc hf M B g σ),
    P.Control ∧
    let c := s.tensorPowers (P.coefficient σ)
    let h := s.frame_tensor hx l hc hf M B g σ hB P J
    s.TerminalEntries hx l hc M B g σ c ∧
      s.ReadExtension hx l hc M D₀ B g σ (P.coefficient σ)
        (s.integral hx l hc M B g σ c h.choose)

set_option maxHeartbeats 1700000 in
theorem frame_of_entries (ha : ArchSize a.Q x) (h : s.EntryModel hx l hc M D₀ hf) :
    s.FrameModel hx l hc M D₀ hf := by
  obtain ⟨B,g,σ,hB,P,J,hdeg,hw,hr⟩ := h
  let c := s.tensorPowers (P.coefficient σ)
  let ht := s.frame_tensor hx l hc hf M B g σ hB P J
  have hp := ht.choose_spec.choose_spec
  exact ⟨B,g,σ,hB,P,J,hdeg,s.direct_of_entries hx l hc M B g σ c ht.choose ht.choose_spec.choose
    ha hp.1 hp.2.2 hw,hr⟩

end Stage

def EntryModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (hf : a.FillingRoom x) (s : a.Stage x) (l : s.Levels)
    (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    letI : Fact l.N.Prime := ⟨l.terminal.prime⟩
    s.EntryModel hx l hc M (a.imageBudget a.charges) hf

theorem frames_of_entries (hm : EntryModels (ω := ω) (j := j) (τ := τ) a) :
    FrameModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [hm,archSize a.Q_pos] with x h ha hx hc hf s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  exact s.frame_of_entries hx l hc M (a.imageBudget a.charges) hf ha (h hx hc hf s l M)

end Colmez.ChosenBottom
