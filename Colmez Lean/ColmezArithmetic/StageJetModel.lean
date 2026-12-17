import ColmezArithmetic.StageJetCover
import ColmezArithmetic.GoodTerminalRigid
import ColmezArithmetic.StageSectionModel

/-!
# The integer model from the two frame comparisons

At the terminal place use the rigid open of the original model.
Every other finite place is handled by the frame over the enlarged
field, with the same tangent directions and the same section value.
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


set_option maxHeartbeats 1000000 in
def JetModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (P : s.PrincipalFrames M B g σ hB),
    P.Control ∧ P.RigidOpen ∧ Nonempty (s.PairFrames hx l hc hf M B g σ) ∧
    s.JetCover hx l hc M B g σ (P.coefficient σ)

set_option maxHeartbeats 1600000 in
theorem integer_of_jet (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (ha : ArchSize a.Q x) (h : s.JetModel hx l hc M hf) :
    s.IntegerModel hx l hc M D₀ (s.action hx l hc) ha hf := by
  obtain ⟨B,g,σ,hB,P,hdeg,hP,⟨J⟩,hr⟩ := h
  let c := s.tensorPowers (P.coefficient σ)
  obtain ⟨T₀,w,hw,hpair,he⟩ := s.frame_tensor hx l hc hf M B g σ hB P J
  have hg := s.derivatives_of_section l M B g σ (P.coefficient σ)
    (s.section_of_pullback l M B g σ (P.coefficient σ) (P.terminalPullback_of_rigid l hj hP))
  have ht : s.TerminalEntries hx l hc M B g σ c := by
    intro ι
    let : PadicPlace l.N := ⟨complexToCp ι⟩
    exact s.poles_of_derivatives hx l hc ι M B g σ (P.coefficient σ) (hg ι)
  have hd := s.direct_of_entries hx l hc M B g σ c T₀ w ha hw he ht
  exact ⟨B,g,σ,P.coefficient,T₀,P.level_one hdeg,
    s.row_of_pairs hx l hc hf M B g σ ha c T₀ hpair,
    s.integer_of_cover hx l hc M D₀ B g σ (P.coefficient σ) T₀
      (s.jointVectors hx l hc) w ha hw he hd hr⟩

end Stage

def JetModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (hf : a.FillingRoom x) (s : a.Stage x) (l : s.Levels)
    (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    letI : Fact l.N.Prime := ⟨l.terminal.prime⟩
    s.JetModel hx l hc M hf

theorem integers_of_jets (hm : JetModels (ω := ω) (j := j) (τ := τ) a) :
    IntegerModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [hm] with x h hx hc ha hf s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  exact s.integer_of_jet hx l hc M (a.imageBudget a.charges) hf s.weil.some.j_eq ha
    (h hx hc hf s l M)

end Colmez.ChosenBottom
