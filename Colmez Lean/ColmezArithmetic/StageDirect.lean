import ColmezArithmetic.StageSplitTest
import ColmezArithmetic.StageRank
import SharedLean.CM.DVRNorm

/-!
# The direct class sum and the source tests at the terminal prime

The optional coefficient DVR is embedded in the p-adic algebraic closure.
Boundedness suffices for the valuation normalization. No numerical
bounds on lengths, clearing determinants or terminal entries occur
in the input data.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l)
    {Z L : Type} [Fintype Z] [Field L] {r : ℕ}
    (c : L →+* L) (G : Matrix Z Z L) (V : Matrix Z (Fin r) L)

attribute [local instance] LevelsData.classes

structure DVRDirect where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [char : CharZero R]
  φ : R →+* PadicAlgCl (s.terminal l).val
  faithful : Function.Injective φ
  bounded : ∀ x, ‖φ x‖ ≤ 1
  H : Type
  [source : AddCommGroup H]
  [moduleH : Module R H]
  F : Type
  [ambient : AddCommGroup F]
  [moduleF : Module R F]
  Y : Type
  ι₀ : H →ₗ[R] F
  U : Module.End R F
  P : Submodule R F
  Q : Submodule R F
  initial : ∀ z, ι₀ z ∈ Q
  translated : ∀ z ∈ P, U z ∈ Q
  u : s.indices hx l d → Q →ₗ[R] R
  j₀ : Rows x 0
  test : ∀ z : Q, (∀ i, (l.N : R) ^ (s.diagram hx).classWeight i j₀ ∣ u i z) → (z : F) ∈ P
  e : H → Y → PadicAlgCl (s.terminal l).val
  direct : ∀ z, (U ^ (m x / 2)) (ι₀ z) ∈ P → ∀ y,
    Nonempty (DirectExpansion (s.terminal l).val (m x / 2) s.f (b a.Q x) (e z y))
  evaluate : ∀ ι : L →+* PadicAlgCl (s.terminal l).val, ∃ (W : Matrix Z Z L)
      (g₁ g₂ : (Fin r → R) →ₗ[R] H) (y₁ y₂ : Z → Y),
    (W.map c)ᵀ * G * W = G ∧
    (∀ z i, ((W * V).map (ι.comp c) *ᵥ (φ ∘ z)) i = e (g₁ z) (y₁ i)) ∧
    (∀ z i, ((W * V).map ι *ᵥ (φ ∘ z)) i = e (g₂ z) (y₂ i))

attribute [local instance] DVRDirect.ring DVRDirect.domain DVRDirect.dvr DVRDirect.char
  DVRDirect.source DVRDirect.moduleH DVRDirect.ambient DVRDirect.moduleF

/-- The direct calculation can use a discrete model or the two split
readings over the valuation rings of the actual complex embeddings. -/
inductive DirectData where
  | discrete (w : s.DVRDirect hx l d c G V)
  | split (h : s.SplitLists hx l d c G V)

variable [IsGalois ℚ K]

theorem dvr_clearing (D₀ : Budget a) (h : D x * A x = T x)
    (w : s.DVRDirect hx l d c G V) :
    TerminalClearing c G V (s.terminal l) (s.stageWindow l D₀).charge
      (s.dimension hx l d * (s.stageWindow l D₀).charge) := by
  obtain ⟨δ, hδ, hφ⟩ := dvr_norm w.φ w.faithful w.bounded
  exact s.terminal_of_tableaux hx l D₀ h c G V w.φ hδ hφ w.ι₀ w.U w.P w.Q
    w.initial w.translated w.u w.j₀ w.test w.e w.direct w.evaluate

theorem direct_clearing (D₀ : Budget a) (h : D x * A x = T x)
    (w : s.DirectData hx l d c G V) :
    TerminalClearing c G V (s.terminal l) (s.stageWindow l D₀).charge
      (s.dimension hx l d * (s.stageWindow l D₀).charge) := by
  cases w with
  | discrete w => exact s.dvr_clearing hx l d c G V D₀ h w
  | split w => exact s.splitLists_clearing hx l d c G V D₀ h w

end Colmez.ChosenBottom.Stage
