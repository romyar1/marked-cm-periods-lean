import ColmezArithmetic.StageCoveredModel
import ColmezArithmetic.StageBaseCover
import ColmezArithmetic.SeparationWeilRankOne
import ColmezArithmetic.BostUniform
import ColmezArithmetic.BostPrimitive

/-!
# A rigid integral section on the polarized stage

The Haar mean is controlled by the integral translates and a bounded
auxiliary normalization obtained using one fixed stage. The hypotheses
make no reference to a direct-image degree or any averaging identity.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

set_option maxHeartbeats 900000 in
def Stage.RigidModel {x : ℕ} (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    [WeilData s.L] : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (P : s.PrincipalFrames M B g σ hB),
    P.RigidOpen

def RigidModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.RigidModel M

set_option maxHeartbeats 2000000 in
theorem jets_of_rigid (hm : RigidModels (ω := ω) (j := j) (τ := τ) a) :
    JetModels (ω := ω) (j := j) (τ := τ) a := by
  obtain ⟨U,hU⟩ := BottomFactor.finite_minimal a.F
  filter_upwards [hm,Stage.mean_of_unit_readings (ω := ω) (j := j) (τ := τ) a U]
    with x h hμ hx hc hf s l M
  let : WeilData s.L := s.weil.some.data
  let : Fact l.N.Prime := ⟨l.terminal.prime⟩
  obtain ⟨B,g,σ,hB,P,hP⟩ := h s M
  have hj := s.weil.some.j_eq
  obtain ⟨hi,hu⟩ := P.primitive_readings hP
  have hbound := hμ s M B g σ P.coefficient (P.rankOne hU hj) hi hu
  have hd : P.Control := by
    apply P.control_of_bound
    rw [show P.basisNorm = fun ρ => Real.log ‖P.coefficient ρ‖ from funext P.basisNorm_eq]
    exact hbound
  exact ⟨B,g,σ,hB,P,hd,hP,⟨s.pairFrames hx l hc hf M B g σ⟩,
    s.jetCover_of_frames hx l hc M B g σ _ hj (P.frameCover hP hd)⟩

end Colmez.ChosenBottom
