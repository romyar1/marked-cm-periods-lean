import ColmezArithmetic.RankStringColumns
import ColmezArithmetic.SeesawColumnLinear

/-!
# Linear map on the outer rows of the stage

The extra scalar gives the two middle string entries in an interior
pair. At the final pair the remaining source string uses just the
last target coordinate, so the extra scalar has no effect.
-/
noncomputable section
open New New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (i : Fin (m x/2))
local notation "a₀" => s.distinguishedRow hx (2*i.val)
local notation "b₀" => s.distinguishedRow hx (2*i.val+2)
local notation "H" => markedUnitary (s.row_split hx l hc) a₀ b₀
local notation "η" => (New.Weil.normNegOne (E := s.L) : 𝔸f s.L)
local notation "c₀" => planeValue (s.row_split hx l hc) a₀ b₀
local notation "Z" => Rows x (2*i.val) ⊕ Rows x (2*i.val+2)

local notation "X" => G.analytic.Y (2*i.val) ⊕ G.analytic.Y (2*i.val+2)

def sourceMap : ((Z → 𝔸f s.L) × 𝔸f s.L) →ₗ[𝔸f s.L] (G.analytic.Y (2*i.val) → 𝔸f s.L) where
  toFun z := gradeColumn (G.firstGrade i) (s.latticeScale hx l hc (2*i.val))
    (fun k ↦ z.1 (.inl k))
    (if 2*i.val+2 ≤ m x - 1 then z.2 else -η * ((s.rowPi hx l hc)⁻¹.val * z.1 (.inr b₀)))
  map_add' z w := by
    erw [← gradeColumn_add]
    congr 1
    split <;> simp [mul_add]
  map_smul' z w := by
    erw [RingHom.id_apply,← gradeColumn_smul]
    congr 1
    split <;> simp [mul_left_comm]

def targetMap : ((Z → 𝔸f s.L) × 𝔸f s.L) →ₗ[𝔸f s.L] (G.analytic.Y (2*i.val+2) → 𝔸f s.L) where
  toFun z := if h : 2*i.val+2 ≤ m x - 1 then
    gradeColumn (G.atGrade (2*i.val+2) h) (s.latticeScale hx l hc (2*i.val+2))
      (fun k ↦ z.1 (.inr k)) (star η * z.2)
    else fun k ↦ z.1 (.inr (pairEndIndex s hx (2*i.val+2) (by omega) k))
  map_add' z w := by
    split
    · erw [← gradeColumn_add]
      congr 1
      simp [mul_add]
    · rfl
  map_smul' z w := by
    split
    · erw [RingHom.id_apply,← gradeColumn_smul]
      congr 1
      simp [mul_left_comm]
    · rfl

def outerMap : ((Z → 𝔸f s.L) × 𝔸f s.L) →ₗ[𝔸f s.L] (X → 𝔸f s.L) where
  toFun z := Sum.elim (G.sourceMap i z) (G.targetMap i z)
  map_add' z w := by funext k; cases k <;> simp
  map_smul' z w := by funext k; cases k <;> simp

theorem outerLift_map : G.outerLift i =
    Matrix.of fun k j ↦ G.outerMap i ((H).val.val.col j,c₀ j) k := rfl

end Colmez.ChosenBottom.Stage.GradedRow
