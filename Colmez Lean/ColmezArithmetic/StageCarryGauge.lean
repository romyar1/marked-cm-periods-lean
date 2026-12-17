import ColmezArithmetic.StageJetPath

/-!
# The last point and the final twist in the path estimate

The change from twice the number of pairs to the rank of the last
edge transports the point, the twist and the vector all at once.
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


private theorem gauge_carry {F : Type} [Field F] [CMType F] {N : ℕ} [Fact N.Prime] [PadicPlace N]
    (n : ℕ → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (κ : InfinitePlace F → ℕ → ℕ) (e : ℕ → InfinitePlace F → ℤ)
    (d : ∀ i, Gf F (n i)) {t m : ℕ} (h : 2*t = m) (v : WeylIndex (n (2*t)) κ → ℂ) :
    weylGauge (p := N) κ (e m) (d m) (carry (fun i => WeylIndex (n i) κ → ℂ) h v) =
      weylGauge (p := N) κ (e (2*t)) (d (2*t)) v := by
  subst m
  rfl

omit [WeilData s.L] in
set_option maxHeartbeats 1150000 in
theorem read_gauge (v : s.Input hx nₜ → ℂ) :
    weylGauge (p := l.N) (s.diagram hx).input (s.diagram hx).twist
      (s.embedLast hx p * gₜ (s.diagram hx).m) (s.carryValue hx v) =
    weylGauge (p := l.N) (s.diagram hx).input ((s.diagram hx).sourceTwist nₜ)
      (s.terminalPoints hx p nₜ * gₜ nₜ) v := by
  have h := gauge_carry (N := l.N) (Rows x) (s.diagram hx).input (s.diagram hx).sourceTwist
    (fun j => s.terminalPoints hx p j * gₜ j) (s.pairingLength hx) v
  have he : s.terminalPoints hx p (s.diagram hx).m = s.embedLast hx p :=
    Pi.mulSingle_eq_same _ _
  rw [(s.diagram hx).final_twist,he] at h
  exact h

end Colmez.ChosenBottom.Stage
