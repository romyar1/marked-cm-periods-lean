import ColmezArithmetic.StageJetIntegral
import ColmezArithmetic.StagePoleEntries
import ColmezArithmetic.StagePairFrame

/-!
# Terminal integrality from translated vacuum entries

Use the self-dual character in every reading, with the same externally
integral coefficients in the entire class sum.
-/
noncomputable section
open New New.Space New.Gf New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [W : WeilData s.L] [Fact l.N.Prime] (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)

def TerminalEntries : Prop :=
  ∀ ι : ℂ ≃+* PadicAlgCl l.N,
    letI : PadicPlace l.N := ⟨complexToCp ι⟩
    letI := weight_split ι l.terminal.stageSplit
    s.PoleEntries hx l hc ι M B g σ c

variable (w : AuxChoice x (s.JointResidues hx l hc) → ℂ)
local notation "Dₜ" => s.selectedVacua hx l hc c (s.jointVectors hx l hc)

set_option maxHeartbeats 1650000 in
theorem direct_of_entries (ha : ArchSize a.Q x) (hw : ∀ t, IsIntegral ℤ (w t))
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w Dₜ)
    (h : s.TerminalEntries hx l hc M B g σ c) :
    s.DirectIntegral hx l hc M B g σ w Dₜ := by
  intro ι
  let : PadicPlace l.N := ⟨complexToCp ι⟩
  let := weight_split ι l.terminal.stageSplit
  exact s.direct_of_jets hx l hc ι M B g σ (residueCharacter (N := l.N) (s.numberPlaces l ι))
    rfl w Dₜ c T₀ ha hw he (residue_nontrivial _)
    (fun t => s.jets_of_poles hx l hc ι M B g σ c (s.jointVectors hx l hc) t (h ι))

end Colmez.ChosenBottom.Stage
