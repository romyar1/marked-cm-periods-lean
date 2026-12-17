import ColmezArithmetic.StageModePath
import ColmezArithmetic.TerminalFourierRead
import ColmezArithmetic.StageAdelicLists

/-!
# Constructing the direct class sum from the values of the modes

Class representatives are chosen before Fourier expansion. No level
condition is imposed on any individual Fourier mode, on any translated
summand, or on a prefix of the chain.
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


variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)
    (χ : AddChar (Fin s.f → ZMod l.N) ℂ)

set_option maxHeartbeats 1450000 in
theorem modes_give_sum (ha : ArchSize a.Q x) (hw : ∀ z, IsIntegral ℤ (w z))
    (h : s.DirectFixed hx l hc ι M B g σ w D₀)
    (hχ : ∀ v, ∃ z, χ (Pi.single v z) ≠ 1)
    (hv : ∀ z q y k, ‖s.modeValue hx l hc ι M B g σ (D₀ z) φ p χ q y k‖ ≤ 1) :
    Nonempty (Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x)
      (s.rawRead hx l hc ι M B g σ w D₀ φ p (s.lastGauge hx l hc ι))) := by
  rw [s.expanded_raw hx l hc ι M B g σ φ p w D₀ h]
  refine expanded_read ι (s.lastAction hx l hc ι) (I := s.DirectTuples hx l hc × Z)
    (columnRank x) χ (s.markedColumn hx l ι) (fun t => w t.2)
    (fun t => s.pathFunctional hx l hc ι M B g σ φ p t.1)
    (fun t => TensorChain.pure (s.directEdge hx l hc ι M B g σ (D₀ t.2)) nₜ)
    (fun t y => TensorChain.pure (s.modeChain hx l hc ι M B g σ (D₀ t.2) χ y) nₜ)
    hχ (columnRank_le hx ha) (fun t => norm_le_one_of_isIntegral ι.toRingHom (hw t.2))
    (fun t => s.chain_fourier hx l hc ι M B g σ (D₀ t.2) χ hχ) ?_
  intro t y k
  rw [s.mode_path]
  exact hv t.2 t.1 y k

variable [PadicPlace l.N]

def IntegralModes : Prop :=
  ∀ ψ : s.Source hx l hc, ψ ∈ s.traceSource hx l hc (s.action hx l hc) →
    s.Prepared hx l hc ι ψ → ∀ u ∈ integralAbove (EndRows x) l.N,
      ∀ z q y k, ‖s.modeValue hx l hc ι M B g σ (D₀ z) ψ u χ q y k‖ ≤ 1

set_option maxHeartbeats 900000 in
theorem direct_of_modes (ha : ArchSize a.Q x) (hw : ∀ z, IsIntegral ℤ (w z))
    (h : s.DirectFixed hx l hc ι M B g σ w D₀)
    (hχ : ∀ v, ∃ z, χ (Pi.single v z) ≠ 1)
    (hv : s.IntegralModes hx l hc ι M B g σ D₀ χ) :
    s.DirectAt hx l hc ι M B g σ w D₀ :=
  fun ψ hψ hu u hi => s.modes_give_sum hx l hc ι M B g σ ψ u w D₀ χ ha hw h hχ
    (hv ψ hψ hu u hi)

end Colmez.ChosenBottom.Stage
