import ColmezArithmetic.RankCompactTuples
import ColmezArithmetic.RankBesselExistence
import ColmezArithmetic.RankPairFixed

/-!
# Integrated levels on the graded row

The compact factor at each stage is relabelled with its marked row
last. The congruence on this row supplies integrality at the terminal
prime. At both auxiliary primes the lower element is principal.
-/
noncomputable section
open New New.Space Matrix New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

abbrev LevelElement (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (i : ℕ) := ↥((s.levels hx l hc).L i)

omit [WeilData s.L] in
set_option maxHeartbeats 900000 in
theorem relabel_congruent (i : ℕ) (b : LevelElement s hx l hc i) :
    (Relabel.finitePart (s.rowCompact hx i).symm b.val).val ∈
      congruenceGL (Ô s.L ∙ (s.rowPi hx l hc).val) Sum.inr := by
  have hu : b.val ∈ stdLevel s.L (Rows x i) := principalLevel_le_stdLevel b.prop.1
  refine ⟨Relabel.integral _ hu, ?_⟩
  rintro ⟨⟩ j
  let e := s.rowCompact hx i
  have hj := b.prop.2.2 () (e j)
  change ((b.val.val.val.submatrix e e - 1) (Sum.inr ()) j) ∈ _
  rw [← submatrix_one_equiv e]
  change (b.val.val.val - 1) (e (.inr ())) (e j) ∈ _
  rw [show e (.inr ()) = _ from s.rowCompact_last hx i]
  exact hj

set_option maxHeartbeats 1300000 in
theorem incl_principal (h : a.FillingRoom x) (i : ℕ) (hi : i ≤ G.analytic.len)
    (b : LevelElement s hx l hc i) :
    (G.analytic.grading i hi).inclXFin (Relabel.finitePart (s.rowCompact hx i).symm b.val) ∈
      (s.characters hx l hc).𝔪.levelOfSubgroup ⊥ := by
  obtain ⟨B,_⟩ := s.exists_realType hx l hc h G.Y G.initial
  let D₀ := s.fillingData hx l hc h B
  have hm := s.filling_ideal hx l hc D₀ rfl (s.fillingData_mem hx l hc h B)
  have hp (p : Places D₀) := Modulus.mem_places_of_ideal_eq_prod (u := place D₀) hm p
  have hb : b.val ∈ (s.characters hx l hc).𝔪.levelOfSubgroup ⊥ :=
    Modulus.principalLevel_le_levelOfSubgroup (by
      rw [(s.characters hx l hc).ideal]
      exact Ideal.subset_span (Set.mem_singleton _)) b.prop.1
  rw [principal_eq hm] at hb ⊢
  refine (G.geometry.grading i hi).inclXFin_mem_levelOf (G.spans i hi) (s.row_split hx l hc)
    (relabel_congruent i b) (fun p hw ↦ (s.terminal_away hx l hc _ hw).1 (hp p))
    (fun p hw ↦ ?_) (Relabel.principal _ hb)
  exact (s.terminal_away hx l hc _ hw).2 (by rw [star_star]; exact hp p)

end Colmez.ChosenBottom.Stage.GradedRow
