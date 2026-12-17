import ColmezArithmetic.RankRowOrder
import ColmezArithmetic.RankRowScales

/-!
# The marked geometric row

Choose all the Hermitian spaces at once. Each graded basis is corrected
by an integral matrix reducing to the identity at all chosen places.
The last space is standard and the first has the exact finite point
required in the standard-coordinate comparison.
-/
noncomputable section
open New New.Space New.Exchange NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]

def RowFrame (r : ℕ) (hr : r ≤ m x - 1) (V : Space s.L (RowIndex x r) (RowSign x r)) : Prop :=
  ∃ k : intGL (RowIndex x r) (Ô s.L),
    (∀ p, intGL.map (reduceAt (s.initialPlace hx l hc p)) k = 1) ∧
    V.xFin.val = gradedLatticeBasis
      ((Equiv.sumCongr (s.rowCompact hx r) (Equiv.refl _)).trans (rowOrder hx r hr))
      (s.rowIdele hx l hc) (s.rowPi hx l hc) (s.latticeScale hx l hc r)
      (skew s.L).defectIdele * k.val.val

set_option maxHeartbeats 1100000 in
theorem exists_rowSpace (r : ℕ) :
    ∃ V : Space s.L (RowIndex x r) (RowSign x r),
      (r = m x → V.IsStd) ∧ ∀ hr : r ≤ m x - 1,
        V.J = gradedGram (rowOrder hx r hr) (l.N : s.L) ∧ s.RowFrame hx l hc r hr V := by
  have hm := m_pos x
  by_cases hr : r ≤ m x - 1
  · let : LocallyUnramifiedCM s.L := s.stage_locally_unramified
    let : Finite (s.InitialPlaces hx l hc) := s.initialFinite hx l hc
    let : IsConjApart (s.initialPlace hx l hc) := s.initialApart hx l hc
    obtain ⟨V,hV,hk⟩ := graded_point (s.initialPlace hx l hc) (rowOrder hx r hr)
      (s.rowCompact hx r) _ (row_count_eq r) (s.rowIdele hx l hc) (s.rowPi hx l hc)
      (skew s.L).defectIdele (s.latticeScale hx l hc r) l.terminal.prime.pos
      (terminal_norm l.terminal.prime (s.branch hx l hc).norm) (skew s.L).star_defectIdele
    exact ⟨V, fun he ↦ False.elim (by omega), fun _ ↦ ⟨hV,hk⟩⟩
  · refine ⟨signedSpace s.L (RowSign x r),?_,fun h ↦ False.elim (hr h)⟩
    rintro rfl
    have he : Even (k x) := even_iff_two_dvd.mpr ⟨_,(half_ranks hx).1.symm⟩
    exact isStd_signedSpace (terminal_sign _ (initial_list he (by omega : k x ≤ 2 * k x)
      (by decide : 0 < (1 : ℕ))))

structure GradedRow where
  Y : s.Lower
  compact : (Y (m x)).IsStd
  gram : ∀ r (hr : r ≤ m x - 1),
    ((s.triangle Y).space 0 r).J = gradedGram (rowOrder hx r hr) (l.N : s.L)
  frame : ∀ r (hr : r ≤ m x - 1), s.RowFrame hx l hc r hr ((s.triangle Y).space 0 r)

set_option maxHeartbeats 1000000 in
theorem exists_gradedRow : Nonempty (s.GradedRow hx l hc) := by
  choose Y hstd hV using s.exists_rowSpace hx l hc
  refine ⟨⟨Y,hstd _ rfl,fun r hr ↦ ?_,fun r hr ↦ ?_⟩⟩
  · cases r <;> exact (hV _ hr).1
  · cases r <;> exact (hV _ hr).2

namespace GradedRow
variable {s hx l hc} (G : s.GradedRow hx l hc)

def atGrade (r : ℕ) (hr : r ≤ m x - 1) :
    Grading ((s.triangle G.Y).space 0 r) (l.N : s.L) (Rows x r) (m x - 1 - r) where
  indexEquiv := rowOrder hx r hr
  gram_eq := G.gram r hr
  N_ne_zero_and_star_eq := ⟨Nat.cast_ne_zero.mpr l.terminal.prime.ne_zero,by simp⟩
  genericConst := s.initialConstant l

abbrev initial : s.InitialGrading l G.Y := G.atGrade 0 (Nat.zero_le _)

theorem constant : G.initial.genericConst = s.initialConstant l := rfl

set_option maxHeartbeats 1000000 in
theorem initialPoint : s.InitialPoint hx l hc (s.latticeScale hx l hc 0) G.Y G.initial := by
  obtain ⟨k,hk,hV⟩ := G.frame 0 (Nat.zero_le _)
  refine ⟨k,hk,?_⟩
  refine hV.trans ?_
  simp only [gradedLatticeBasis, Nat.sub_zero, stage_string_odd hx, ite_true]
  rfl

end GradedRow
end Colmez.ChosenBottom.Stage
