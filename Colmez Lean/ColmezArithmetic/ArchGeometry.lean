import ColmezArithmetic.ArchBranch
import ColmezArithmetic.ArchJet
import Colmez.ArchWindow

/-!
# Actual diagrams along all upper edges

The single diagram of the terminal group determines all earlier ones
by truncation below their ranks. Consecutive ranks differ by 2 V.
We verify the full-source-height determinant condition of
`New.IsLiftWeight`, and use the same diagrams to prove the row and
degree parts of the archimedean window hypotheses.
-/

noncomputable section
namespace Colmez.Arch.Restriction

open New Fintype Finset Real

variable {I : Type} [DecidableEq I] (d : Restriction I)

def rank (j : ℕ) := d.k + j * (2 * d.V)

/-- The heights k, k + v, …, k + (m−1)v, with v = t+1. -/
def Grid : Prop :=
  0 < d.V ∧ ∀ h : ℕ, h ∈ d.heights ↔ ∃ j < d.m, h = d.rank j

/-- The actual rank progression with m edges. -/
def progression (K V H o a m : ℕ) (marks : Finset I) (hK : 0 < K)
    (hV : V ≤ H) (ho : K ≤ o + 2 * H) (hm : 0 < m) : Restriction I where
  K := K
  V := V
  H := H
  o := o
  a := a
  marks := marks
  heights := (range m).image fun j => 2 * K + j * (2 * V)
  hK := hK
  hV := hV
  hfirst := ho
  start := mem_image.mpr ⟨0, mem_range.mpr hm, by simp⟩
  lower h hh := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hh
    exact Nat.le_add_right _ _

omit [DecidableEq I] in
theorem progression_grid {K V H o a m : ℕ} (marks : Finset I) (hK : 0 < K)
    (hV : V ≤ H) (ho : K ≤ o + 2 * H) (hm : 0 < m) (hv : 0 < V) :
    let p := progression K V H o a m marks hK hV ho hm
    p.m = m ∧ p.Grid := by
  intro p
  have hi : StrictMono (fun j : ℕ => 2 * K + j * (2 * V)) :=
    fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos two_pos hv)) _
  have he : p.m = m := (card_image_of_injective _ hi.injective).trans (card_range m)
  refine ⟨he, hv, fun h => ?_⟩
  rw [he]
  simp only [p, progression, rank, k, mem_image, mem_range, eq_comm]

def sourceTwist (j : ℕ) (_ : I) : ℤ :=
  if j = 0 then 0 else d.K + ((j : ℤ) - 1) * d.V - (d.o + (2 * (j : ℤ) + 1) * d.H)

def pairTwist (j : ℕ) (_ : I) : ℤ :=
  d.K + ((j : ℤ) + 1) * d.V - (d.o + (2 * (j : ℤ) + 3) * d.H)

omit [DecidableEq I] in
theorem rank_strict (hg : d.Grid) : StrictMono d.rank := by
  intro j l hj
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (Nat.mul_pos two_pos hg.1)) _

omit [DecidableEq I] in
theorem final_twist : d.sourceTwist d.m = d.twist := by
  have hm : 0 < d.m := card_pos.mpr ⟨d.k, d.start⟩
  funext i
  simp only [sourceTwist, ite_eq_right hm.ne', twist]

theorem source_row (i : I) (h : ℕ) (hh : h < d.k) :
    d.input i h = if h = 1 then d.singles i else 0 := by
  have hn : h ∉ d.heights := fun ht => hh.not_ge (d.lower h ht)
  simp [input, shorten, keep, hh.ne, hn]

theorem lift_weight {n n' : Type} [Fintype n] [Fintype n'] {j : ℕ} (hg : d.Grid)
    (hj : j < d.m) (hn : card n = d.rank j) (hn' : card n' = d.rank (j + 1)) :
    IsLiftWeight n n' d.input (d.pairTwist j) (d.sourceTwist j) := by
  have hu := d.rank_strict hg
  have hk : 2 ≤ d.k := Nat.mul_le_mul_left 2 d.hK
  have hbase : d.k ≤ d.rank j := Nat.le_add_right _ _
  have hstep : card n < card n' := by rw [hn, hn']; exact hu (Nat.lt_succ_self _)
  refine ⟨fun i => ⟨hstep.le, ?_⟩, hstep, ?_⟩
  · intro h hh
    obtain ⟨hh₁, hh₂⟩ := mem_Ioo.mp hh
    change card n < h at hh₁
    change h < card n' at hh₂
    rw [hn] at hh₁
    rw [hn'] at hh₂
    have hx : h ∉ d.heights := by
      intro hx
      obtain ⟨l, _, rfl⟩ := (hg.2 h).mp hx
      have := hu.lt_iff_lt.mp hh₁
      have := hu.lt_iff_lt.mp hh₂
      omega
    simp [input, shorten, keep, hx, show h ≠ 1 by omega, show h ≠ d.k by omega]
  · funext i
    have hmem : d.rank j ∈ d.heights := (hg.2 _).mpr ⟨j, hj, rfl⟩
    rw [hn]
    by_cases hj0 : j = 0
    · subst j
      have hz : d.rank 0 = d.k := by simp [rank]
      have hstart : d.k ∈ d.heights := d.start
      simp [sourceTwist, pairTwist, hz, input, shorten, keep, show d.k ≠ 1 by omega,
        hstart, first, b, Nat.cast_sub d.hfirst, Nat.cast_sub d.hV]
      ring
    · have hl : d.k < d.rank j := by
        simpa only [rank, zero_mul, add_zero] using hu (Nat.pos_of_ne_zero hj0)
      simp [sourceTwist, pairTwist, hj0, input, shorten, keep, show d.rank j ≠ 1 by omega,
        hl.ne', hmem, b, Nat.cast_sub d.hV]
      ring

/-- A polynomial multiple of o+1, before inserting the specific
polynomial growth of the ranks and H. -/
def extra (r : ℕ) := r ^ 2 * (d.o + 4 * d.H)

theorem degree (i : I) {r : ℕ} (hr : 1 < r) :
    ∃ b ≤ d.extra r, (∑ h ∈ range r, h * d.input i h) = d.singles i + b := by
  let f (h : ℕ) := (if h = d.k then d.first else 0) +
    (if h ∈ d.heights.erase d.k then d.b else 0) + d.keep i h
  refine ⟨∑ h ∈ range r, h * f h, ?_, ?_⟩
  · calc
      _ ≤ ∑ _h ∈ range r, r * (d.o + 4 * d.H) := by
        refine sum_le_sum fun h hh => Nat.mul_le_mul (mem_range.mp hh).le ?_
        unfold f first keep b
        split_ifs <;> omega
      _ = d.extra r := by simp [extra, sq, mul_assoc]
  · have he (h : ℕ) : h * d.input i h =
        (if h = 1 then d.singles i else 0) + h * f h := by
      by_cases h1 : h = 1 <;> simp [h1, input, shorten, f, add_assoc]
    simp only [he, sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (mem_range.mpr hr)]

variable [Fintype I] {S : Type} [Fintype S]

/-- The edge data are indexed by the two actual row types. The cutoff
works concurrently at every infinite place and every embedding. -/
def edge (n n' : Type) [Fintype n] [Fintype n'] (rate B cap : ℝ)
    (logNorm : S → ℝ) (u : S → I → ℝ) : Edge S I where
  r := card n
  H := d.a + d.extra (card n') + 1
  d := card (I × n' × n)
  h := card (n' × n)
  B := B
  rate := rate
  logNorm := logNorm
  row := rowLengths n' d.input
  u := u
  extra := d.extra (card n')
  cap := cap

theorem geometry {n n' : Type} [Fintype n] [Fintype n'] {j : ℕ} (hg : d.Grid)
    (hj : j < d.m) (hn : card n = d.rank j) (hn' : card n' = d.rank (j + 1))
    (rate B : ℝ) (logNorm : S → ℝ) (u : S → I → ℝ) {cap v : ℝ} (hc : 0 ≤ cap)
    (hmarked : ∀ i ∈ d.marks, mean (fun σ => u σ i) = v)
    (hall : ∀ i, mean (fun σ => u σ i) ≤ cap) :
    (d.edge n n' rate B cap logNorm u).Bounds d.marks d.a v := by
  have h := d.lift_weight hg hj hn hn'
  have hr : 1 < card n' := by
    have hk : 2 ≤ d.k := Nat.mul_le_mul_left 2 d.hK
    have : d.k ≤ d.rank j := Nat.le_add_right _ _
    have hh := h.2.1
    omega
  refine ⟨Nat.succ_pos _, hc, ?_, ?_, hmarked, hall⟩
  · intro i
    simp only [edge, rowLengths_sum h]
    exact d.degree i hr
  · intro i
    simp only [edge, rowLengths_sum h]
    obtain ⟨b, hb, hdeg⟩ := d.degree i hr
    rw [hdeg, singles]
    split <;> omega

omit [DecidableEq I] [Fintype I] in
/-- The charged terminal output has rank n_m−1. Every old rank is
strictly below it because the increment is at least two. -/
theorem below_terminal (hg : d.Grid) {r : ℕ} (hr : r + 1 = d.rank d.m) :
    ∀ j ∈ d.heights, j < r := by
  intro j hj
  obtain ⟨l, hl, rfl⟩ := (hg.2 _).mp hj
  have hle := (d.rank_strict hg).monotone (Nat.succ_le_of_lt hl)
  have hadd : d.rank (l + 1) = d.rank l + 2 * d.V := by unfold rank; ring
  rw [Nat.succ_eq_add_one, hadd] at hle
  have := hg.1
  omega

/-- The norm hypothesis used at the auxiliary and terminal levels
follows at every conjugate from the CM norm equation. -/
theorem level_norm {E : Type} [Field E] [CMType E] {z : E} {N : ℕ}
    (hz : z * star z = N) (φ : E →+* ℂ) (σ : ℂ →+* ℂ) :
    ‖σ (φ z)‖ ^ 2 = N := by
  have hc := congrArg (σ.comp φ) hz
  rw [map_mul, map_star_complex, map_natCast, Complex.star_def, Complex.mul_conj'] at hc
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact hc

end Colmez.Arch.Restriction
