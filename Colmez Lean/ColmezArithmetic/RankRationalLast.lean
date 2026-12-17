import ColmezArithmetic.RankRationalColumns

/-!
# The final grade-zero part in the marked order

The endpoint equivalence sends the extra coordinate to the marked
row. Its preimage in the lower sum is the only string vector, divided
by the generator of the terminal ideal. There is no isotropic column.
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

private def endOrder (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = (s.diagram hx).m) :
    EndRows x ⊕ Unit ≃ Rows x r := by
  subst r
  exact s.lastRow hx

omit [WeilData s.L] in
private theorem endOrder_last (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ)
    (hr : r = (s.diagram hx).m) : endOrder s hx r hr (.inr ()) = s.distinguishedRow hx r := by
  subst r
  exact (s.distinguishedRow_end hx).symm

def pairEndOrder (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = m x) :
    RowIndex x r ⊕ Unit ≃ Rows x r := by
  subst r
  exact (Equiv.sumCongr (endpointRows x hx) (Equiv.refl _)).trans
    (endOrder s hx (m x) (s.grid hx).1.symm)

omit [WeilData s.L] in
theorem pairEndOrder_last (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = m x) :
    pairEndOrder s hx r hr (.inr ()) = s.distinguishedRow hx r := by
  subst r
  exact endOrder_last s hx (m x) (s.grid hx).1.symm

omit [WeilData s.L] in
theorem pairEndOrder_old (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = m x)
    (k : RowIndex x r) : pairEndIndex s hx r hr k = pairEndOrder s hx r hr (.inl k) := by
  subst r
  rfl


local notation "A₀" => G.firstGrade i

def finalRawIndex (_h : ¬ 2*i.val+2 ≤ m x - 1) : Z → X :=
  Sum.elim (Sum.inl ∘ (A₀).indexEquiv ∘ Sum.inl)
    (Sum.elim Sum.inr (fun _ ↦ Sum.inl ((A₀).indexEquiv (.inr ⟨0,by omega⟩))) ∘
      (pairEndOrder s hx (2*i.val+2) (by omega)).symm)

variable (h : ¬ 2*i.val+2 ≤ m x - 1)

include h in
theorem isotropicRaw_last : G.isotropicRaw i = 0 := by
  refine Matrix.ext fun k j ↦ ?_
  simp only [isotropicRaw,Matrix.of_apply]
  rcases k with k|k <;> dsimp only [Sum.elim_inl,Sum.elim_inr]
  · obtain ⟨k|k,rfl⟩ := (A₀).indexEquiv.surjective k <;>
      simp [analytic,Triangle.analyticRow,sourceRaw,h,rawColumn]
  · simp [targetRaw,h]

set_option maxHeartbeats 1500000 in
theorem inclusionRaw_last :
    G.inclusionRaw i = Matrix.of fun k j ↦ if k = G.finalRawIndex i h j then
      if j = .inr b₀ then ((s.branch hx l hc).z : s.L)⁻¹ else 1 else 0 := by
  have he : 2*i.val+2 = m x := by omega
  have hc' (k : Fin (m x - 1 - 2*i.val)) : k.val = 0 := by omega
  refine Matrix.ext fun k j ↦ ?_
  simp only [inclusionRaw,Matrix.of_apply]
  rcases j with j|j
  · rcases k with k|k <;> dsimp only [Sum.elim_inl,Sum.elim_inr]
    · obtain ⟨k|k,rfl⟩ := (A₀).indexEquiv.surjective k <;>
        simp [analytic,Triangle.analyticRow,sourceRaw,h,rawColumn,finalRawIndex,Pi.single_apply] <;> erw [Equiv.symm_apply_apply] <;> rfl
    · simp [analytic,Triangle.analyticRow,targetRaw,h,finalRawIndex]
  · obtain ⟨j|⟨⟩,rfl⟩ := (pairEndOrder s hx _ he).surjective j <;> rcases k with k|k <;> dsimp only [Sum.elim_inl,Sum.elim_inr]
    · obtain ⟨k|k,rfl⟩ := (A₀).indexEquiv.surjective k <;>
        simp [analytic,Triangle.analyticRow,sourceRaw,h,rawColumn,finalRawIndex,
          ← pairEndOrder_last s hx _ he]
    · simp [analytic,Triangle.analyticRow,targetRaw,h,finalRawIndex,Pi.single_apply,
        ← pairEndOrder_last s hx _ he]
      erw [pairEndOrder_old]
      simp
      split_ifs <;> first | rfl | grind
    · obtain ⟨k|k,rfl⟩ := (A₀).indexEquiv.surjective k <;>
        simp [analytic,Triangle.analyticRow,sourceRaw,h,rawColumn,finalRawIndex,
          ← pairEndOrder_last s hx _ he,hc',Fin.ext_iff] <;>
        erw [Equiv.symm_apply_apply] <;> simp [show m x - 1 - 2*i.val = 1 by omega]
    · simp [analytic,Triangle.analyticRow,targetRaw,h,finalRawIndex,Pi.single_apply]
      erw [pairEndOrder_old]
      simp

end Colmez.ChosenBottom.Stage.GradedRow
