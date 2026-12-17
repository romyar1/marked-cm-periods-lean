import ColmezArithmetic.RankGradedRow
import ColmezArithmetic.RankCompactGrading
import ColmezArithmetic.RankAnalyticRow
import New.UpperBound.Seesaw.GluedLevel

/-!
# Realizing the analytic row at a marked stage

The actual arrow data give the Heisenberg frequency bound. The graded
frames and their valuations give the lattice hypotheses. The only
remaining support question is vanishing on split lattices.
-/
noncomputable section
open New New.Space New.Exchange NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L]

namespace GradedRow
variable (G : s.GradedRow hx l hc)

def geometry : (s.triangle G.Y).Filling (m x - 1) where
  N := l.N
  X := RowWidth x
  grading r hr := markedGrade (G.atGrade r hr) (s.rowCompact hx r)
  constant _ _ := rfl

theorem spans (r : ℕ) (hr : r ≤ m x - 1) :
    (G.geometry.grading r hr).SpansLattice (s.rowIdele hx l hc) (s.rowPi hx l hc)
      (s.latticeScale hx l hc r) (skew s.L).defectIdele := by
  obtain ⟨k,_,hk⟩ := G.frame r hr
  exact ⟨k.val,k.prop,hk⟩

theorem incl_integral (r : ℕ) (hr : r ≤ m x - 1)
    {g : Gf s.L (RowWidth x r ⊕ Unit)}
    (hg : g.val ∈ congruenceGL (Ô s.L ∙ (s.rowPi hx l hc).val) Sum.inr) :
    (G.geometry.grading r hr).inclXFin g ∈ stdLevel s.L (RowIndex x r) :=
  (G.geometry.grading r hr).inclXFin_mem_stdLevel (G.spans r hr) (s.row_split hx l hc) hg

end GradedRow

def rowAuxiliary (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x) :
    Auxiliary (s.characters hx l hc).𝔪 (m x - 1 + 1) :=
  { (s.characters hx l hc).u with
    large := by rw [Nat.sub_add_cancel (m_pos x)]; exact (s.characters hx l hc).u.large }

namespace GradedRow
variable (G : s.GradedRow hx l hc)

abbrev analytic := (s.triangle G.Y).analyticRow G.geometry (s.rowAuxiliary hx l hc)
  (o a.Q x) (R x ^ 8)

theorem frequency : G.analytic.FrequencyBound (s.rowIdele hx l hc) := by
  refine frequency_of_residues G.analytic (s.characters hx l hc).𝔪 ?_
    ((s.triangle G.Y).residues G.geometry (s.rowAuxiliary hx l hc) (o a.Q x) (R x ^ 8))
  rw [rowIdele, inv_div]

set_option maxHeartbeats 900000 in
theorem bounded (W : (G.analytic.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (hs : (withSource G.analytic W).VanishesAtSplit (s.rowPlaces hx l hc)) :
    (withSource G.analytic W).Bounded :=
  bounded_of_frequency _ (s.row_split hx l hc) (β := (skew s.L).defectIdele)
    (a := s.rowIdele hx l hc) G.spans (fun _ _ ↦ s.row_valuation hx l hc) G.frequency hs

end GradedRow
end Colmez.ChosenBottom.Stage
