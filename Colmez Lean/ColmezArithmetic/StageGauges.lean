import ColmezArithmetic.StageAdapted
import ColmezArithmetic.TerminalGauges

/-!
# Three source gauges on the same space of forms

The inputs at N describe translation as a sum of integral Schur
operators, and compare the two gauges at the chosen representatives.
The direct class expansions are used only in the adapted gauge before
restriction. This constructs the complete direct data at the stage.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
attribute [local instance] LevelsData.classes

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (d : s.LevelsData l) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    {Z : Type} [Fintype Z] {r : ℕ}
    (c : B.L →+* B.L) (G : Matrix Z Z B.L) (V : Matrix Z (Fin r) B.L)

abbrev Arguments := Gf s.L (Rows x 0)

set_option maxHeartbeats 600000 in
structure DVRGauges where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [char : CharZero R]
  φ : R →+* s.CpN l
  faithful : Function.Injective φ
  bounded : ∀ x, ‖φ x‖ ≤ 1
  H : Type
  [source : AddCommGroup H]
  [moduleH : Module R H]
  F : Type
  [ambient : AddCommGroup F]
  [moduleF : Module R F]
  ι₀ : H →ₗ[R] F
  U : Module.End R F
  O : Terminal.Gauge φ F s.Arguments (s.Input hx 0)
  P : Terminal.Gauge φ F s.Arguments (s.Input hx 0)
  Q : Terminal.Gauge φ F s.Arguments (s.Input hx 0)
  integral : ∀ z, ι₀ z ∈ O.ball bounded
  ordinary : Q.Transfers O 1
  translation : Q.Transfers P U
  rep : StdClasses (d.L 0) → s.Arguments
  field : ∀ z : Q.ball bounded, ∀ c i, ∃ y, φ y = Q.atPoint z (rep c) i
  j₀ : Rows x 0
  comparison : Q.Compared P rep (l.N : R) j₀
  Y : Type
  e : H → Y → s.CpN l
  adapted : ∀ z, (U ^ (m x / 2)) (ι₀ z) ∈ P.ball bounded → ∀ y,
    s.AdaptedEntry hx l hc M B (e z y)
  evaluate : ∀ ι : B.L →+* s.CpN l, ∃ (W : Matrix Z Z B.L)
      (g₁ g₂ : (Fin r → R) →ₗ[R] H) (y₁ y₂ : Z → Y),
    (W.map c)ᵀ * G * W = G ∧
    (∀ z i, ((W * V).map (ι.comp c) *ᵥ (φ ∘ z)) i = e (g₁ z) (y₁ i)) ∧
    (∀ z i, ((W * V).map ι *ᵥ (φ ∘ z)) i = e (g₂ z) (y₂ i))

attribute [local instance] DVRGauges.ring DVRGauges.domain DVRGauges.dvr DVRGauges.char
  DVRGauges.source DVRGauges.moduleH DVRGauges.ambient DVRGauges.moduleF

set_option maxHeartbeats 700000 in
def dvr_of_gauges (w : s.DVRGauges hx l hc d M B c G V) : s.DVRDirect hx l d c G V where
  R := w.R
  φ := w.φ
  faithful := w.faithful
  bounded := w.bounded
  H := w.H
  F := w.F
  Y := w.Y
  ι₀ := w.ι₀
  U := w.U
  P := w.P.ball w.bounded
  Q := w.Q.ball w.bounded
  initial z := w.Q.transfer w.O w.bounded w.ordinary (w.ι₀ z) (w.integral z)
  translated := w.Q.transfer w.P w.bounded w.translation
  u := w.Q.coordinate w.bounded w.rep w.faithful w.field
  j₀ := w.j₀
  test := w.Q.test w.P w.bounded w.faithful w.rep w.field (l.N : w.R)
    (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr l.terminal.prime.ne_zero) w.j₀ w.comparison
  e := w.e
  direct z hz y := s.adapted_direct hx l hc M B (w.adapted z hz y)
  evaluate := w.evaluate

/-- The two choices make the same coordinate test, with separate
coefficient rings allowed for the two embeddings in the split case. -/
inductive SourceGauges where
  | discrete (w : s.DVRGauges hx l hc d M B c G V)
  | split (h : s.SplitLists hx l d c G V)

def direct_of_gauges (w : s.SourceGauges hx l hc d M B c G V) :
    s.DirectData hx l d c G V :=
  match w with
  | .discrete g => .discrete (s.dvr_of_gauges hx l hc d M B c G V g)
  | .split h => .split h

end Colmez.ChosenBottom.Stage
