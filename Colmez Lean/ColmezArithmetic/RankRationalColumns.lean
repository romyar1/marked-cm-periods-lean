import ColmezArithmetic.RankFlipFactor
import ColmezArithmetic.SeesawRationalColumn

/-!
# The rational columns of the definite subspace and the extra plane

The interior inclusion sends each definite vector to itself. At the
endpoint, the last marked coordinate goes to the only string vector
divided by the generator of the terminal ideal. The extra plane
column is the sum of the two middle vectors in the interior.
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

def sourceRaw (z : Z → s.L) (c : s.L) : G.analytic.Y (2*i.val) → s.L :=
  rawColumn (G.firstGrade i) (fun k ↦ z (.inl k))
    (if 2*i.val+2 ≤ m x - 1 then c else ((s.branch hx l hc).z : s.L)⁻¹ * z (.inr b₀))

def targetRaw (z : Z → s.L) (c : s.L) : G.analytic.Y (2*i.val+2) → s.L :=
  if h : 2*i.val+2 ≤ m x - 1 then
    rawColumn (G.atGrade (2*i.val+2) h) (fun k ↦ z (.inr k)) c
  else fun k ↦ z (.inr (pairEndIndex s hx (2*i.val+2) (by omega) k))

def inclusionRaw : Matrix X Z s.L := Matrix.of fun k j ↦
  Sum.elim (G.sourceRaw i (Pi.single j 1) 0) (G.targetRaw i (Pi.single j 1) 0) k

def isotropicRaw : Matrix X Unit s.L := Matrix.of fun k _ ↦
  Sum.elim (G.sourceRaw i 0 1) (G.targetRaw i 0 1) k

set_option maxHeartbeats 850000 in
theorem sourceRaw_definite (j : Z) :
    (d j * (f)⁻¹.val) • ((G.analytic.space (2*i.val)).xFin⁻¹.val *ᵥ
      fun k ↦ φ (G.sourceRaw i (Pi.single j 1) 0 k)) =
      G.sourceMap i (Pi.single j 1,0) := by
  apply rawColumn_scaled (G.firstGrade i) _ _ _ u
  · intro k
    by_cases hj : (.inl k : Z) = j
    · subst j; simp [s.pairFactor_left]
    · simp [hj]
  · by_cases h : 2*i.val+2 ≤ m x - 1
    · simp [h]
    · by_cases hj : (.inr b₀ : Z) = j
      · subst j
        simp [h,s.pairFactor_last hx l hc i h,s.rowPi_inv,mul_assoc]
      · simp [hj,h]

set_option maxHeartbeats 850000 in
theorem targetRaw_definite (j : Z) :
    d j • ((G.analytic.space (2*i.val+2)).xFin⁻¹.val *ᵥ
      fun k ↦ φ (G.targetRaw i (Pi.single j 1) 0 k)) =
      G.targetMap i (Pi.single j 1,0) := by
  simp only [targetRaw,targetMap,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases h : 2*i.val+2 ≤ m x - 1
  · rw [dite_eq_left h,dite_eq_left h]
    apply rawColumn_scaled (G.atGrade (2*i.val+2) h) _ _ _ v
    · intro k
      by_cases hj : (.inr k : Z) = j
      · subst j
        have hk : k ∉ s.scaledRows hx i := by simp [scaledRows,show 2*i.val+2 ≠ m x by omega]
        simp [s.pairFactor_right hx l hc i k hk]
      · simp [hj]
    · simp
  · rw [dite_eq_right h,dite_eq_right h]
    have he : 2*i.val+2 = m x := by omega
    have ht : (G.analytic.space (2*i.val+2)).IsStd := by
      rw [show 2*i.val+2 = G.analytic.len+1 by have := G.length_eq; omega]
      exact G.terminal_std
    have hx' : (G.analytic.space (2*i.val+2)).xFin = 1 := by
      simp [xFin,IsStd.point_eq_one]
    rw [hx',inv_one,Units.val_one,Matrix.one_mulVec]
    funext k
    by_cases hj : (.inr (pairEndIndex s hx _ he k) : Z) = j
    · subst j
      have hk : pairEndIndex s hx _ he k ∉ s.scaledRows hx i := by
        rw [scaledRows,ite_eq_left he]
        exact pairEndIndex_ne s hx _ he k
      simp [s.pairFactor_right hx l hc i _ hk]
    · simp [hj]

end Colmez.ChosenBottom.Stage.GradedRow
