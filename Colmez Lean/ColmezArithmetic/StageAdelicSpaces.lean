import ColmezArithmetic.TerminalAdelicMatrix
import ColmezArithmetic.StageTerminalBasis

/-!
# Cost of the actual terminal operator

For the marked level, the class and tableaux index is the initial
dimension. Both sets of columns are tested by the same operator on
the source forms over the full valuation ring.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf NumberField SharedLean.CM Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
attribute [local instance] LevelsData.classes
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N] [PadicPlace l.N]
    (hι : ιₚ = complexToCp ι)
    {Z L : Type} [Fintype Z] [Field L] {r : ℕ}

local notation "i₀" => s.rowCompact hx 0

local notation "S₀" => s.factorHalf hx l hc


def ReadsAt (V : Matrix Z (Fin r) (PadicAlgCl l.N)) : Prop :=
  Reading ι i₀ S₀ ((s.levels hx l hc).L 0) (s.diagram hx).input (m x / 2) s.f (b a.Q x) V

variable [IsGalois ℚ K]

def ClearedAt (D₀ : Budget a) (V : Matrix Z (Fin r) (PadicAlgCl l.N)) : Prop :=
  ∃ C : Matrix (Fin r) (Fin r) (PadicAlgCl l.N),
    Real.exp (-(s.dimension hx l (s.levels hx l hc) * (s.stageWindow l D₀).charge)) ≤ ‖C.det‖ ∧
    ∀ i j, ‖(V * C) i j‖ ≤ Real.exp (2 * (s.stageWindow l D₀).charge)

end Colmez.ChosenBottom.Stage
