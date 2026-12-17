import ColmezArithmetic.StageEntryModel
import ColmezArithmetic.StageTerminalPullback
import ColmezArithmetic.StageAnalyticRead
import ColmezArithmetic.StageRationalPairs

/-!
# The geometric comparisons from sections and rational splittings

The translated section at the terminal place is a single copy of
the marked CM variety. Away from that place we use the analytic
expansion at the integral representatives on one enlarged chart.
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
    [W : WeilData s.L] [Fact l.N.Prime] (hf : a.FillingRoom x)

set_option maxHeartbeats 1550000 in
def SectionModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (P : s.PrincipalFrames M B g σ hB)
      (J : s.RationalPairs hx l hc hf M B g σ),
    P.Control ∧
    let c := s.tensorPowers (P.coefficient σ)
    let h := s.frame_tensor hx l hc hf M B g σ hB P (s.pairFramesOf hx l hc hf M B g σ J)
    s.TerminalPullback l M B g σ (P.coefficient σ) ∧
      s.AnalyticExtension hx l hc M D₀ B g σ (P.coefficient σ)
        (s.integral hx l hc M B g σ c h.choose)

set_option maxHeartbeats 1900000 in
theorem entry_of_section (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (h : s.SectionModel hx l hc M D₀ hf) : s.EntryModel hx l hc M D₀ hf := by
  obtain ⟨B,g,σ,hB,P,J,hdeg,hw,hr⟩ := h
  have hg := s.derivatives_of_section l M B g σ (P.coefficient σ)
    (s.section_of_pullback l M B g σ (P.coefficient σ) hw)
  refine ⟨B,g,σ,hB,P,s.pairFramesOf hx l hc hf M B g σ J,hdeg,?_,
    s.read_of_analytic hx l hc M D₀ B g σ (P.coefficient σ) hj _ hr⟩
  intro ι
  let : PadicPlace l.N := ⟨complexToCp ι⟩
  exact s.poles_of_derivatives hx l hc ι M B g σ (P.coefficient σ) (hg ι)

end Stage

def SectionModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (hf : a.FillingRoom x) (s : a.Stage x) (l : s.Levels)
    (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    letI : Fact l.N.Prime := ⟨l.terminal.prime⟩
    s.SectionModel hx l hc M (a.imageBudget a.charges) hf

theorem entries_of_sections (hm : SectionModels (ω := ω) (j := j) (τ := τ) a) :
    EntryModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [hm] with x h hx hc hf s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  exact s.entry_of_section hx l hc M (a.imageBudget a.charges) hf s.weil.some.j_eq (h hx hc hf s l M)

end Colmez.ChosenBottom
