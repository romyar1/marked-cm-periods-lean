import ColmezArithmetic.StageCarryGauge
import ColmezArithmetic.TerminalGaugeBlock
import ColmezArithmetic.StageDirectFixed

/-!
# The direct class sum from one-edge integrality

The pair comparison supplies invariance. Every remaining valuation
condition is on a single ordinary jet in a finite Fourier mode, prior
to moving the bases and before forming any classes.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical TensorProduct
namespace Colmez.ChosenBottom.Stage
open Scales Terminal RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (d : ∀ r, (s.arrowSpace r).finitePart)

local notation "Pₜ" => weightPlaces s.L ι
local notation "Sₜ" => s.factorHalf hx l hc
local notation "Xₜ" => RowWidth x
local notation "iₜ" => s.rowCompact hx
local notation "gₜ" => s.markedBasis hx l hc ι
local notation "πₜ" => s.markedRep hx l hc ι
local notation "Kₜ" => s.upperEdge hx l hc M B g σ
local notation "Lₜ" => s.thetaEdges hx l hc ι iₜ gₜ M B g σ d



local notation "nₜ" => 2 * (m x / 2)
variable (φ : s.Source hx l hc) (p : s.Points)


variable [PadicPlace l.N] (χ : AddChar (Fin s.f → ZMod l.N) ℂ)


variable (hι : ιₚ = complexToCp ι)
include hι

omit [WeilData s.L] in
set_option maxHeartbeats 1350000 in
theorem last_action_le (hp : p ∈ integralAbove (EndRows x) l.N) (v : s.Input hx nₜ → ℂ)
    (hv : weylGauge (p := l.N) (s.diagram hx).input ((s.diagram hx).sourceTwist nₜ)
      (s.terminalPoints hx p nₜ * gₜ nₜ) v ≤ 1) :
    ∀ j, ‖s.lastAction hx l hc ι (ι ∘ s.carryValue hx v) j‖ ≤ 1 := by
  rw [← s.read_gauge hx l hc ι p v] at hv
  have he : iₜ (s.diagram hx).m (.inr ()) = s.lastRow hx (.inr ()) :=
    (s.rowCompact_last hx _).trans (s.distinguishedRow_end hx)
  exact block_gauge ι (iₜ (s.diagram hx).m) (s.lastRow hx) he (s.branch hx l hc).norm hι
    (s.diagram hx).twist p (s.carryValue hx v) hp hv

variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)

omit [Fintype Z] in
set_option maxHeartbeats 1250000 in
theorem modes_of_jets (h : ∀ z, s.IntegralJets hx l hc ι M B g σ (D₀ z) χ) :
    s.IntegralModes hx l hc ι M B g σ D₀ χ := by
  intro ψ _ hψ u hu z q y
  exact s.last_action_le hx l hc ι u hι hu _
    (s.jet_path hx l hc ι M B g σ (D₀ z) ψ u χ hψ (h z) q y)

variable (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)

set_option maxHeartbeats 1450000 in
theorem direct_of_jets (ha : ArchSize a.Q x) (hw : ∀ z, IsIntegral ℤ (w z))
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w D₀)
    (hχ : ∀ v, ∃ z, χ (Pi.single v z) ≠ 1)
    (h : ∀ z, s.IntegralJets hx l hc ι M B g σ (D₀ z) χ) :
    s.DirectAt hx l hc ι M B g σ w D₀ :=
  s.direct_of_modes hx l hc ι M B g σ w D₀ χ ha hw (s.direct_fixed hx l hc ι M B g σ c T₀ w D₀ he)
    hχ (s.modes_of_jets hx l hc ι M B g σ χ hι D₀ h)

end Colmez.ChosenBottom.Stage
