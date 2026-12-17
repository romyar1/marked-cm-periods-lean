import ColmezArithmetic.StageJetModel
import ColmezArithmetic.StageRigidJets
import ColmezArithmetic.RankCompleteFrames
import ColmezArithmetic.SeparationWeilPrimitiveFrames

/-!
# Stage hypotheses on the polarized CM variety alone

The lattice and the integral section are independent of all source
forms and all three levels. The common extension condition concerns
the rigidification, tangent directions and the section value.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    [W : WeilData s.L] [Fact l.N.Prime] (hf : a.FillingRoom x)



set_option maxHeartbeats 850000 in
def CoveredModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (V : s.PrimitiveFrames M B g σ hB),
    s.FrameCover M B g σ (V.principal.coefficient σ)

set_option maxHeartbeats 1100000 in
theorem jet_of_cover (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (h : s.CoveredModel M) : s.JetModel hx l hc M hf := by
  obtain ⟨B,g,σ,hB,V,hv⟩ := h
  exact ⟨B,g,σ,hB,V.principal,V.principal_control,V.rigid,⟨s.pairFrames hx l hc hf M B g σ⟩,
    s.jetCover_of_frames hx l hc M B g σ _ hj hv⟩

end Stage

def CoveredModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.CoveredModel M

theorem jets_of_covers (hm : CoveredModels (ω := ω) (j := j) (τ := τ) a) :
    JetModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [hm] with x h hx hc hf s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  exact s.jet_of_cover hx l hc M hf s.weil.some.j_eq (h s M)

end Colmez.ChosenBottom
