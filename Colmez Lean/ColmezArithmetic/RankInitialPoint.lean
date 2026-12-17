import ColmezArithmetic.RankGradedPoint
import ColmezArithmetic.RankPointData

/-!
# The initial space of the marked lower row

The corrected finite lattice, the rational grading and its generic
constant are chosen before the Bessel systems. Any unitary idele
can be used for the scalar on the string.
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
    [WeilData s.L] (η : unitary (𝔸f s.L))

def InitialPoint (Y : s.Lower) (F : s.InitialGrading l Y) : Prop :=
  ∃ k : intGL (InitialRows x) (Ô s.L),
    (∀ p, intGL.map (reduceAt (s.initialPlace hx l hc p)) k = 1) ∧
    ((s.triangle Y).space 0 0).xFin.val = gradedLatticeBasis
      ((Equiv.sumCongr (s.compactOrder hx) (Equiv.refl _)).trans F.indexEquiv)
      1 (terminalIdele l.terminal.prime (s.branch hx l hc).norm) η (skew s.L).defectIdele * k.val.val

set_option maxHeartbeats 1000000 in
theorem exists_initialPoint :
    ∃ (Y : s.Lower) (F : s.InitialGrading l Y),
      (Y (m x)).IsStd ∧ F.genericConst = s.initialConstant l ∧ s.InitialPoint hx l hc η Y F := by
  let : LocallyUnramifiedCM s.L := s.stage_locally_unramified
  let : Finite (s.InitialPlaces hx l hc) := s.initialFinite hx l hc
  let : IsConjApart (s.initialPlace hx l hc) := s.initialApart hx l hc
  have hε : negCount (originSign (RankChain.label (k := k x) (M := m x)) 0) = (m x - 1 + 1) / 2 := by
    rw [initial_count, Nat.sub_add_cancel (m_pos x)]
  obtain ⟨V,hV,hk⟩ := graded_point (s.initialPlace hx l hc) (gradedOrder hx) (s.compactOrder hx)
    _ hε 1 (terminalIdele l.terminal.prime (s.branch hx l hc).norm) (skew s.L).defectIdele η
    l.terminal.prime.pos (terminal_norm l.terminal.prime (s.branch hx l hc).norm) (skew s.L).star_defectIdele
  let Y : s.Lower := signedRow (Fin (Scales.t x)) V
  let F : s.InitialGrading l Y := {
    indexEquiv := gradedOrder hx
    gram_eq := hV
    N_ne_zero_and_star_eq := ⟨Nat.cast_ne_zero.mpr l.terminal.prime.ne_zero,by simp⟩
    genericConst := s.initialConstant l }
  refine ⟨Y,F,?_,rfl,hk⟩
  have he : Even (k x) := even_iff_two_dvd.mpr ⟨_,(half_ranks hx).1.symm⟩
  exact signedRow_standard _ V (initial_list he (by omega : k x ≤ 2 * k x) (by decide : 0 < (1 : ℕ))) (m_pos x)

end Colmez.ChosenBottom.Stage
