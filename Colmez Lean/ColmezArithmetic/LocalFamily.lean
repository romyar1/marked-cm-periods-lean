import ColmezArithmetic.LocalEstimate

/-!
# Integral combinations of translated Schur entries

Ranks and weights are local to the edge. The sums may include the
matrix factors of a change of integral gauge and the expansion of a
standard translate. Their coefficients lie in the valuation ring.
-/

noncomputable section
namespace Colmez.Local

open New New.GL Finset Fintype

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime]
    {H a : ℕ} {B : ℝ}

/-- A finite family of jets on one edge. The input and output ranks
may be different. -/
structure Family (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] where
  n : Type
  m : Type
  J : Type
  [finN : Fintype n]
  [finM : Fintype m]
  [finJ : Fintype J]
  [decN : DecidableEq n]
  [decM : DecidableEq m]
  κ : I → ℕ → ℕ
  fits : FitsRanks (fun _ : I => n) (fun _ : I => m) κ
  F : J → MvPowerSeries (I × m × n) ℂ_[p]

namespace Family

attribute [instance] finN finM finJ decN decM

variable (L : Family I p)

def Ordinary : Prop :=
  ∃ R : DifferentialRing (I × L.m × L.n) p, ∀ j, L.F j ∈ R.ring

def cost (i : I) : ℝ := columns L.κ (card L.m) i

/-- The coordinate may be a finite integral combination of entries
in different rows, columns and translates of this edge. -/
def Represents (x : PadicAlgCl p) : Prop :=
  ∃ (k : ℕ) (w : Fin k → valRingCp p) (j : Fin k → L.J)
    (r : Fin k → WeylIndex L.m L.κ) (s : Fin k → WeylIndex L.n L.κ),
    (x : ℂ_[p]) = ∑ b, (w b : ℂ_[p]) * schurJet L.κ (L.F (j b)) (r b) (s b)

/-- Truncated geometric input, with a common variable budget B. -/
def Good (P : ExitPlan I) (H a : ℕ) (B : ℝ) : Prop :=
  1 < card L.m ∧ boxes L.κ (card L.m) ≤ H ∧
  (↑(card I * card L.m ^ 3 : ℕ) : ℝ) ≤ B ∧
  (∀ i ∈ P.marks, L.κ i 1 = a) ∧
  ∃ t : I → ℂ_[p], P.ScaleBound p t ∧
    ∀ u : Lists I L.n L.m (valRingCp p), ∃ D : Frame P H u,
      ∀ j, D.Translated (pullback (scaled t u) (L.F j))

variable {L} {x : PadicAlgCl p}

theorem Represents.bound (h : L.Represents x) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j r s, ‖schurJet L.κ (L.F j) r s‖ ≤ c) : ‖x‖ ≤ c := by
  obtain ⟨k, w, j, r, s, hx⟩ := h
  rw [← PadicComplex.norm_extends p x, hx]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc
  intro b _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (w b).property).trans (hf _ _ _)

theorem Represents.integral (h : L.Represents x) (ho : L.Ordinary) : ‖x‖ ≤ 1 := by
  obtain ⟨R, hR⟩ := ho
  exact h.bound zero_le_one fun j => R.schur_le (hR j) L.fits

/-- The numerical input of the good-prime chain bound, deduced from
the local frame comparisons on this edge. -/
theorem Represents.saving (h : L.Represents x) {P : ExitPlan I}
    (hg : L.Good P H a B) (hx : x ≠ 0) :
    (∑ i ∈ P.marks, ∑ l ∈ P.S,
      ((a : ℝ) * (p : ℝ)⁻¹ ^ l - L.cost (P.target i l))) -
        B * (1 + Real.logb p H) ≤ -Real.logb p ‖x‖ := by
  obtain ⟨hm, hℓ, hB, ha, t, ht, hgeom⟩ := hg
  have h₁ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h₀ := zero_lt_one.trans h₁
  have he := h.bound (Real.rpow_nonneg h₀.le _) (P.schur t ht L.fits L.F hℓ hm ha hgeom)
  have hlog : 0 ≤ Real.logb p H := (Nat.cast_nonneg _).trans (Real.natLog_le_logb H p)
  rw [le_neg, neg_sub, Real.logb_le_iff_le_rpow h₁ (norm_pos_iff.mpr hx)]
  exact he.trans (Real.rpow_le_rpow_of_exponent_le h₁.le
    (sub_le_sub (mul_le_mul_of_nonneg_right hB (by positivity)) le_rfl))

end Family
end Colmez.Local
