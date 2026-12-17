import ColmezArithmetic.StageRigidModel
import ColmezArithmetic.SeparationWeilBaseStage
import ColmezArithmetic.GraphFibre

/-!
# Reducing the hypotheses to a marked polarization

The original direct image need not be free. A finite extension supplies
a primitive section and preserves the prescribed division points.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Filter CategoryTheory
open scoped Classical
namespace Colmez.ChosenBottom
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

set_option maxHeartbeats 1100000 in
def Stage.PolarizedAt {x : ℕ} (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    [WeilData s.L] (B : CMModel (ω.comp M.ι) (s.field.induce S)) : Prop :=
  ∃ (g : B.Fock)
      (σ : B.L →+* ℂ) (hB : B.Eigenchart) (I : Type) (N : LineBundle B.C.A.left I) (k : I),
    (∀ y, σ (B.φ y) = (ω.comp M.ι) y) ∧ s.FinitePolarization M B g σ hB N k ∧
    Nonempty (∀ ρ, s.DivisionMarking M B g σ hB ρ) ∧
    CMExponential.Projective (Refinement.fibre σ B.C.A)

def Stage.PolarizedModel {x : ℕ} (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    [WeilData s.L] : Prop :=
  ∃ B, s.PolarizedAt M B

def PolarizedModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.PolarizedModel M

set_option maxHeartbeats 1600000 in
theorem rigid_of_polarized (hm : PolarizedModels (ω := ω) (j := j) (τ := τ) a) :
    RigidModels (ω := ω) (j := j) (τ := τ) a := by
  filter_upwards [hm] with x h s M
  let : WeilData s.L := s.weil.some.data
  obtain ⟨B,g,σ,hB,I,N,k,hmark,Q,⟨hd⟩,J,hJ,A,emb,aux⟩ := h s M
  obtain ⟨F,hF,_,e,P,_,_,hP⟩ := Stage.FinitePolarization.exists_principal Q hmark hd emb aux
    (galoisClosureC B.L)
  exact ⟨B.extend e,B.extendFock e g,F.val.toRingHom,B.extend_eigen e hB,P,hP⟩

end Colmez.ChosenBottom
