import ColmezArithmetic.RankWeylTail
import ColmezArithmetic.RankMomentRoom
import ColmezArithmetic.RankFillingCoordinates

/-!
# The degree term in the ratio of moments

The signed parameter is a relabelling of the same consecutive
segment and descending string at every infinite place. We thus
obtain one real sum repeated f times, even when the input weight
is supported only at the marked places.
-/
noncomputable section
open New NumberField SharedLean.CM Real Finset
open scoped Classical
namespace Colmez.RankChain

private theorem string_estimate {k m L t v : ℝ} (hm : 1 ≤ m) (hk : m ≤ k)
    (ht : t ∈ Set.Icc 0 (2*L))
    (hl : m * ((k - 1) * t) ≤ v) (hu : v ≤ m * ((k - 1 + m) * (t + m⁻¹))) :
    |v - m * k * t| ≤ 2 * m ^ 2 * L + 2 * k := by
  have hm₀ : 0 < m := by linarith
  have he : m * ((k-1+m) * (t + m⁻¹)) = m * (k-1+m)*t + (k-1+m) := by
    field_simp
  rw [he] at hu
  obtain ⟨ht₀,ht'⟩ := ht
  have h₁ := mul_le_mul_of_nonneg_right (show m ≤ m ^ 2 by nlinarith) ht₀
  have h₂ := mul_le_mul_of_nonneg_left ht' (sq_nonneg m)
  have h₃ := mul_nonneg hm₀.le ht₀
  rw [abs_le]
  constructor <;> linarith

open Scales

theorem string_error {Q x : ℕ} (h : FillingSize Q x) (hQ : 0 < Q) :
    |(∑ j : Fin (m x), column (initial (o Q x) (R x ^ 8) : Start (k x) (m x) → ℤ) (.inr j)) -
      m x * (k x : ℝ) * log (o Q x)| ≤ 2 * (m x : ℝ)^2 * L Q x + 2 * k x := by
  have hx := h.huge
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  have hm := m_le_x (by omega : 4 ≤ x)
  have he (j : Fin (m x)) := column_tail ((Y_pos x).trans_le h.short) h.height_large h.tail_room j
  have h₁ := sum_le_sum (s := univ) (fun j _ ↦ (he j).1)
  have h₂ := sum_le_sum (s := univ) (fun j _ ↦ (he j).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_sub (by omega : 1 ≤ k x),Nat.cast_one] at h₁ h₂
  exact string_estimate (by exact_mod_cast m_pos x) (Nat.cast_le.mpr (hm.trans hk))
    (h.log_short hQ) h₁ h₂

end Colmez.RankChain

namespace Colmez.ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hB : s.RealType hx l Y F B)

local notation "D₀" => s.fillingData hx l hc h B

include hB

theorem fillingData_degree :
    log (D₀).besselDegree + s.f * (∑ i ∈ Ico (k x-1) (R x), log (i.factorial : ℝ)) =
      s.f * ∑ j : Fin (m x), column (initial (o a.Q x) (R x ^ 8) :
        Start (k x) (m x) → ℤ) (.inr j) := by
  let := s.fillingFrame hx l Y F
  have he (v : InfinitePlace s.L) := log_weyl_initial (s.fillingParam hx l Y F v)
    (s.initialIndex hx l Y F) (o := o a.Q x) (H := R x ^ 8) (fun _ ↦ rfl)
    h.toArchSize.lower_offset
  have he' (v : InfinitePlace s.L) := he v
  have ha := sum_congr (s₁ := univ) rfl (fun v _ ↦ he' v)
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
    lower_rank hx] at ha
  rw [Filling.besselDegree, log_prod (fun v _ ↦ ((D₀).besselSystem v).deg_pos.ne')]
  refine Eq.trans ?_ ha
  exact congrArg (· + _) (sum_congr rfl fun v _ ↦ congrArg log (hB v).deg_eq)

theorem fillingData_degree_error :
    |log (D₀).besselDegree + s.f * (∑ i ∈ Ico (k x-1) (R x), log (i.factorial : ℝ)) -
      s.f * (m x : ℝ) * k x * log (o a.Q x)| ≤
        s.f * (2 * (m x : ℝ)^2 * Scales.L a.Q x + 2 * k x) := by
  rw [s.fillingData_degree hx l hc h Y F B hB, mul_assoc (s.f : ℝ), mul_assoc (s.f : ℝ),
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (string_error h.toFillingSize a.Q_pos) (by positivity)

end Colmez.ChosenBottom.Stage
