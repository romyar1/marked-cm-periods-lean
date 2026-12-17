import ColmezArithmetic.RankRationalColumns

/-!
# Coordinates of the interior grade-zero part

The odd strings supply two middle vectors. Their sum equals the
isotropic column. The remaining columns are the literal inclusions
of the two compact parts.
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

theorem outer_card_even : Even (Fintype.card (G.analytic.Y (2*i.val)) +
    Fintype.card (G.analytic.Y (2*i.val+2))) := by
  change Even (Fintype.card (RowIndex x (2*i.val)) + Fintype.card (RowIndex x (2*i.val+2)))
  simp only [RowIndex,column_card,Fintype.card_fin,Nat.add_mul]
  rw [Nat.even_iff]
  omega

omit [WeilData s.L] in
theorem string_odd (hx : 8 ≤ x) (i : Fin (m x/2)) : Odd (m x - 1 - 2*i.val) := by
  have := (half_edges hx).1
  rw [Nat.odd_iff]
  omega

variable (h : 2*i.val+2 ≤ m x - 1)

local notation "A₀" => G.firstGrade i
local notation "C₂" => G.atGrade (2*i.val+2) h

set_option maxHeartbeats 1000000 in
theorem inclusionRaw_middle :
    G.inclusionRaw i = inclMatrix s.L
      (Sum.map ((A₀).indexEquiv ∘ Sum.inl) ((C₂).indexEquiv ∘ Sum.inl)) := by
  refine Matrix.ext fun k j ↦ ?_
  simp only [inclusionRaw,Matrix.of_apply]
  rcases k with k|k <;> dsimp only [Sum.elim_inl,Sum.elim_inr]
  · obtain ⟨k|k,rfl⟩ := (A₀).indexEquiv.surjective k <;> cases j <;>
      simp [analytic,Triangle.analyticRow,sourceRaw,h,rawColumn,inclMatrix,Matrix.one_apply,Pi.single_apply] <;> erw [Equiv.symm_apply_apply] <;> rfl
  · obtain ⟨k|k,rfl⟩ := (C₂).indexEquiv.surjective k <;> cases j <;>
      simp [analytic,Triangle.analyticRow,targetRaw,h,rawColumn,inclMatrix,Matrix.one_apply,Pi.single_apply] <;> erw [Equiv.symm_apply_apply] <;> rfl

set_option maxHeartbeats 1000000 in
theorem isotropicRaw_middle :
    G.isotropicRaw i =
      inclMatrix s.L (fun _ : Unit ↦ Sum.inl ((A₀).indexEquiv
        (.inr ⟨(m x - 1 - 2*i.val)/2, by omega⟩))) +
      inclMatrix s.L (fun _ : Unit ↦ Sum.inr ((C₂).indexEquiv
        (.inr ⟨(m x - 1 - (2*i.val+2))/2, by
          have := (half_edges hx).1
          omega⟩))) := by
  have := (half_edges hx).1
  refine Matrix.ext fun k j ↦ ?_
  simp only [isotropicRaw,Matrix.of_apply]
  rcases k with k|k <;> dsimp only [Sum.elim_inl,Sum.elim_inr]
  · obtain ⟨k|k,rfl⟩ := (A₀).indexEquiv.surjective k <;>
      simp [analytic,Triangle.analyticRow,sourceRaw,h,rawColumn,inclMatrix,Matrix.one_apply,Fin.ext_iff] <;>
      erw [Equiv.symm_apply_apply] <;> simp
    split_ifs <;> first | rfl | omega
  · obtain ⟨k|k,rfl⟩ := (C₂).indexEquiv.surjective k <;>
      simp [analytic,Triangle.analyticRow,targetRaw,h,rawColumn,inclMatrix,Matrix.one_apply,Fin.ext_iff] <;>
      erw [Equiv.symm_apply_apply] <;> simp
    split_ifs <;> first | rfl | omega

end Colmez.ChosenBottom.Stage.GradedRow
