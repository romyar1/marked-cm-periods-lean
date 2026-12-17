import ColmezArithmetic.SeesawFlipColumn
import ColmezArithmetic.RankRationalColumns

/-!
# Terminal image of the common middle string

Only the terminal component enters the lift of the neighboring columns.
On this component the auxiliary ratio disappears. The same rational
column supplies both strings, with one factor of the flip on the left.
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
local notation "e" => terminalIdem (s.factorHalf hx l hc)
local notation "u" => s.latticeScale hx l hc (2*i.val)
local notation "v" => s.latticeScale hx l hc (2*i.val+2)
local notation "f" => flipFactor s.L
local notation "φ" => algebraMap s.L (𝔸f s.L)
local notation "d" => s.pairFactor hx l hc i
local notation "r" => e * Units.val (f) * Subtype.val (u)

set_option maxHeartbeats 850000 in
theorem sourceRaw_plane :
    (r * (f)⁻¹.val) • ((G.analytic.space (2*i.val)).xFin⁻¹.val *ᵥ
      fun k ↦ φ (G.sourceRaw i 0 1 k)) =
      e • G.sourceMap i (0,1) := by
  simp only [sourceMap,LinearMap.coe_mk,AddHom.coe_mk]
  apply rawColumn_scaled₂ _ (G.firstGrade i) _ _ _ u
  · intro k; simp
  · by_cases h : 2*i.val+2 ≤ m x - 1
    · simp only [h,ite_true,map_one,mul_one]
      rw [mul_right_comm, mul_assoc e, Units.mul_inv,mul_one,mul_comm]
    · simp [h]

set_option maxHeartbeats 850000 in
theorem targetRaw_plane :
    r • ((G.analytic.space (2*i.val+2)).xFin⁻¹.val *ᵥ
      fun k ↦ φ (G.targetRaw i 0 1 k)) =
      e • G.targetMap i (0,1) := by
  simp only [targetRaw,targetMap,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · rename_i h
    apply rawColumn_scaled₂ _ (G.atGrade (2*i.val+2) h) _ _ _ v
    · intro k; simp
    · rw [map_one,mul_one]
      exact s.pairFactor_next hx l hc i h
  · simp [← Pi.zero_def]

end Colmez.ChosenBottom.Stage.GradedRow
