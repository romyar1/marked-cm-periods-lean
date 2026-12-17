import ColmezArithmetic.RankStringFrame
import ColmezArithmetic.SeesawOddRows
import ColmezArithmetic.SeesawPlaneCoefficient

/-!
# Explicit outer columns at the marked stage

The definite entries are read from the rank-one matrix. On an
interior pair the two odd strings receive conjugate multiples of
one plane coefficient. On the last pair the marked target entry
passes to the remaining source string instead.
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

private def endCompact (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = (s.diagram hx).m) :
    EndRows x ⊕ Unit ≃ Rows x r := by
  subst r
  exact s.lastRow hx

private theorem endCompact_last (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ)
    (hr : r = (s.diagram hx).m) : endCompact s hx r hr (.inr ()) = s.distinguishedRow hx r := by
  subst r
  exact (s.distinguishedRow_end hx).symm

def pairEndIndex (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = m x) :
    RowIndex x r ↪ Rows x r := by
  subst r
  exact ((endpointRows x hx).toEmbedding.trans .inl).trans
    (endCompact s hx (m x) (s.grid hx).1.symm).toEmbedding

theorem pairEndIndex_ne (s : a.Stage x) (hx : 8 ≤ x) (r : ℕ) (hr : r = m x)
    (k : RowIndex x r) : pairEndIndex s hx r hr k ≠ s.distinguishedRow hx r := by
  subst r
  let f := endCompact s hx (m x) (s.grid hx).1.symm
  change f (.inl (endpointRows x hx k)) ≠ s.distinguishedRow hx (m x)
  rw [← endCompact_last s hx (m x) (s.grid hx).1.symm]
  exact f.injective.ne (by simp)

local notation "a₀" => s.distinguishedRow hx (2*i.val)
local notation "b₀" => s.distinguishedRow hx (2*i.val+2)
local notation "H" => markedUnitary (s.row_split hx l hc) a₀ b₀
local notation "η" => (New.Weil.normNegOne (E := s.L) : 𝔸f s.L)
local notation "c₀" => planeValue (s.row_split hx l hc) a₀ b₀
local notation "Z" => Rows x (2*i.val) ⊕ Rows x (2*i.val+2)

def sourceOuter (j : Z) : G.analytic.Y (2*i.val) → 𝔸f s.L :=
  gradeColumn (G.firstGrade i) (s.latticeScale hx l hc (2*i.val))
    (fun k ↦ (H).val.val (.inl k) j)
    (if 2*i.val+2 ≤ m x - 1 then c₀ j
      else -η * ((s.rowPi hx l hc)⁻¹.val * (H).val.val (.inr b₀) j))

def targetOuter (j : Z) : G.analytic.Y (2*i.val+2) → 𝔸f s.L :=
  if h : 2*i.val+2 ≤ m x - 1 then
    gradeColumn (G.atGrade (2*i.val+2) h) (s.latticeScale hx l hc (2*i.val+2))
      (fun k ↦ (H).val.val (.inr k) j) (star η * c₀ j)
  else fun k ↦ (H).val.val (.inr (pairEndIndex s hx (2*i.val+2) (by omega) k)) j

def outerLift : G.PairLeft i :=
  Matrix.of fun k j ↦ Sum.elim (G.sourceOuter i j) (G.targetOuter i j) k

set_option maxHeartbeats 900000 in
theorem sourceOuter_integral (j : Z) :
    G.sourceOuter i j ∈ stdLattice s.L (G.analytic.Y (2*i.val)) := by
  have ho : Odd (m x - 1 - 2*i.val) := by
    have := (half_edges hx).1
    rw [Nat.odd_iff]
    omega
  unfold sourceOuter
  refine gradeColumn_integral (G.firstGrade i) (s.rowCompact hx (2*i.val))
    (G.spans (2*i.val) (by omega)) ho _ _ ?_ ?_ ?_
  · intro k hk
    rw [s.rowCompact_last] at hk
    exact marked_entry_other (s.row_split hx l hc) a₀ b₀ _ j (by simpa using hk) (by simp)
  · rw [s.rowCompact_last]
    exact marked_entry_clear (s.row_split hx l hc) a₀ b₀ _ j
  · rw [s.rowCompact_last]
    split
    · exact source_correction (s.row_split hx l hc) a₀ b₀ j
    · exact last_correction (s.row_split hx l hc) a₀ b₀ j

set_option maxHeartbeats 900000 in
theorem targetOuter_integral (j : Z) :
    G.targetOuter i j ∈ stdLattice s.L (G.analytic.Y (2*i.val+2)) := by
  rw [targetOuter]
  split
  · rename_i h
    have ho : Odd (m x - 1 - (2*i.val+2)) := by
      have := (half_edges hx).1
      rw [Nat.odd_iff]
      omega
    refine gradeColumn_integral (G.atGrade (2*i.val+2) h) (s.rowCompact hx (2*i.val+2))
      (G.spans (2*i.val+2) h) ho _ _ ?_ ?_ ?_
    · intro k hk
      rw [s.rowCompact_last] at hk
      exact marked_entry_other (s.row_split hx l hc) a₀ b₀ _ j (by simp) (by simpa using hk)
    · rw [s.rowCompact_last]
      exact marked_entry_clear (s.row_split hx l hc) a₀ b₀ _ j
    · rw [s.rowCompact_last]
      exact target_correction (s.row_split hx l hc) a₀ b₀ j
  · intro k
    exact marked_entry_other (s.row_split hx l hc) a₀ b₀ _ j (by simp)
      (Sum.inr_injective.ne (pairEndIndex_ne s hx _ (by omega) k))

theorem outerLift_integral : IsIntMatrix (Ô s.L) (G.outerLift i) := by
  rintro (k|k) j
  · exact G.sourceOuter_integral i j k
  · exact G.targetOuter_integral i j k

end Colmez.ChosenBottom.Stage.GradedRow
