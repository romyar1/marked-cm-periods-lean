import ColmezArithmetic.RankOuterMap
import ColmezArithmetic.SeesawOuterMap

/-!
# The block form of the outer inclusion

Only the distinguished target coordinate changes sides. It does
so on precisely the pair for which the last string is empty.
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

def outerEmbedding : G.PairLeft i :=
  scaledEmbedding (s.characters hx l hc).𝔪 (s.scaledRows hx i) (G.outerMap i) (s.factorHalf hx l hc)

theorem targetMap_source (j : Rows x (2*i.val)) :
    G.targetMap i (Pi.single (.inl j) 1,0) = 0 := by
  have hz : (fun k ↦ (Pi.single (.inl j) (1 : 𝔸f s.L) : Z → 𝔸f s.L) (.inr k)) = 0 := by
    funext k; simp
  simp only [targetMap,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · erw [hz,mul_zero,gradeColumn_zero]
  · funext k; simp

theorem sourceMap_target (j : Rows x (2*i.val+2)) (hj : j ∉ s.scaledRows hx i) :
    G.sourceMap i (Pi.single (.inr j) 1,0) = 0 := by
  have hz : (fun k ↦ (Pi.single (.inr j) (1 : 𝔸f s.L) : Z → 𝔸f s.L) (.inl k)) = 0 := by
    funext k; simp
  simp only [sourceMap,LinearMap.coe_mk,AddHom.coe_mk,hz]
  split
  · exact gradeColumn_zero _ _
  · rename_i h
    have he : 2*i.val+2 = m x := by omega
    have hj' : b₀ ≠ j := Ne.symm (by rw [scaledRows,ite_eq_left he] at hj; exact hj)
    simp [hj']
    exact gradeColumn_zero _ _

theorem targetMap_scaled (j : Rows x (2*i.val+2)) (hj : j ∈ s.scaledRows hx i) :
    G.targetMap i (Pi.single (.inr j) 1,0) = 0 := by
  have hh : 2*i.val+2 = m x ∧ j = b₀ := by
    unfold scaledRows at hj
    split at hj
    · exact ⟨by assumption,hj⟩
    · simp at hj
  obtain ⟨he,rfl⟩ := hh
  simp only [targetMap,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · omega
  · funext k
    simp [Pi.single_apply]
    exact pairEndIndex_ne s hx _ he k

theorem outer_blocks : RowBlocks (s.scaledRows hx i) (G.outerEmbedding i) := by
  constructor
  · intro k j
    simp [outerEmbedding,scaledEmbedding,Matrix.mul_diagonal,outerBasic_apply,outerMap,
      G.targetMap_source i]
  · intro k j hj
    simp [outerEmbedding,scaledEmbedding,Matrix.mul_diagonal,outerBasic_apply,outerMap,
      G.sourceMap_target i j hj]
  · intro k j hj
    simp [outerEmbedding,scaledEmbedding,Matrix.mul_diagonal,outerBasic_apply,outerMap,
      G.targetMap_scaled i j hj]

end Colmez.ChosenBottom.Stage.GradedRow
