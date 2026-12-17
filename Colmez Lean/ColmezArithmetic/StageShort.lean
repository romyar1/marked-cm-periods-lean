import ColmezArithmetic.StageUpper
import ColmezArithmetic.ShortBasis
import ColmezArithmetic.SeparationLiftLevels
import ColmezArithmetic.StageKernels

/-!
# The chosen integrated levels and the unrestricted short basis

All ranks have trivial stabilizers from the two distinct auxiliary
characteristics. At the initial rank there is exactly one row at each
long mark. This gives the precise constant in equation (rawshort)
before taking the scalar differences.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Module Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

abbrev levels := s.integratedLevels hx l (s.branch hx l hc).z (s.branch hx l hc).aux
    (s.branch hx l hc).norm (s.branch hx l hc).aux_norm

theorem free (r : ℕ) (g : Gf s.L (Rows x r)) :
    classAut stdRatPoints ((s.levels hx l hc).L r) g = ⊥ :=
  s.integrated_free hx l _ _ _ _ r g

abbrev Source := s.sourceSpace hx l (s.levels hx l hc)

theorem source_rank :
    finrank ℂ (s.Source hx l hc) = s.dimension hx l (s.levels hx l hc) :=
  s.source_dimension hx l (s.levels hx l hc) rfl (s.free hx l hc 0)

theorem source_boxes (h : D x * A x = T x) :
    New.boxes (s.diagram hx).input (Fintype.card (Rows x 0)) = A x * Scales.a a.Q x := by
  have hk : 1 < k x := lt_of_lt_of_le (by omega) (k_bounds (by omega)).1
  have he : (s.diagram hx).k = k x := (half_ranks hx).1
  rw [row_zero, New.boxes]
  have hr (i : InfinitePlace s.L) :
      ∑ j ∈ range (k x), j * (s.diagram hx).input i j = (s.diagram hx).singles i := by
    rw [sum_eq_single_of_mem 1 (mem_range.mpr hk), one_mul,
      (s.diagram hx).source_row i 1 (he.symm ▸ hk), ite_eq_left rfl]
    intro j hj hj'
    rw [(s.diagram hx).source_row i j ((mem_range.mp hj).trans_eq he.symm),
      ite_eq_right hj', mul_zero]
  simp only [hr, Arch.Restriction.singles, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, smul_eq_mul]
  change s.long.card * Scales.a a.Q x = _
  rw [s.long_card h]

def initialBound := RankSource.shortBound (modulus (a := a) (x := x)) s.f
  (k x) (A x * Scales.a a.Q x)

theorem rawShort_eq : s.rawShort = 4 ^ s.f * s.initialBound := rfl

theorem short_span :
    Submodule.span ℂ {φ : s.Source hx l hc | Short.IsShort s.initialBound φ.val} = ⊤ := by
  have hn : Nonempty (Rows x 0) :=
    Fintype.card_pos_iff.mp (by rw [row_zero]; have := (k_bounds (by omega : 4 ≤ x)).1; omega)
  have : NeZero (q a.Q x) := ⟨(q_pos a.Q_pos x).ne'⟩
  have : NeZero (modulus (a := a) (x := x)) :=
    ⟨Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero a.F)) (q_pos a.Q_pos x).ne'⟩
  have hd : (↑(modulus (a := a) (x := x)) : 𝓞 s.L) ∈ differentIdeal ℤ (𝓞 s.L) :=
    stage_different a.F s.L (n := q a.Q x)
  apply Short.span_isShort_eq_top (M := s.f * k x + A x * Scales.a a.Q x)
    (s.free hx l hc 0) hd
  · rw [s.source_boxes hx hc, row_zero, mul_comm (k x)]
    exact le_rfl
  · unfold initialBound RankSource.shortBound shortBasisConst
    rw [row_zero, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact le_rfl

end Colmez.ChosenBottom.Stage
