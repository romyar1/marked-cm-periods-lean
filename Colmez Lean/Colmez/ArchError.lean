import Colmez.ArchChain

/-!
# Polynomial size of one weighted Schur edge

We bound the terms before summing over the lifts. In particular, the
vacuum contribution is controlled by the mean of the logarithms of
the rank-one norms. No individual embedding bound on these norms is
used. The polynomial P may depend on the stage.
-/

noncomputable section
namespace Colmez.Arch

open Real Fintype

variable {S I : Type*} [Fintype S] [Fintype I]

/-- Pointwise-in-the-stage estimates for the dimensions and scalar
quantities in §7. The factor o + 1 occurs only on the extra boxes. -/
structure Edge.Size (e : Edge S I) (P o : ℝ) : Prop where
  cells : e.h ≤ P
  dimension : (e.d : ℝ) ≤ Fintype.card I * P
  coefficient : |e.B| ≤ Fintype.card I * P
  normalization : |mean e.logNorm| ≤ Fintype.card I * P
  decay : |log (1 - exp (-e.rate / 4))| ≤ P
  cutoff : |log (2 * (e.H : ℝ) + 2)| ≤ P
  tangent : |e.cap| ≤ P
  extra : (e.extra : ℝ) ≤ P * (o + 1)

/-- The normalization bound follows from the product identity for the
height of a fixed multiple and the Bost identity for a primitive vacuum. -/
theorem normalization_size (u : S → ℝ) {P F B : ℝ} {e f : ℕ} (he : 0 < e)
    (hprod : (e : ℝ) * F = e * (f * B))
    (hbost : mean u = F / 2 + f / 4 * log (2 * Real.pi))
    (hB : |B / 2 + log (2 * Real.pi) / 4| ≤ P) :
    |mean u| ≤ f * P := by
  have hF := mul_left_cancel₀ (Nat.cast_pos.mpr he : (0 : ℝ) < e).ne' hprod
  rw [hbost, hF, show f * B / 2 + f / 4 * log (2 * Real.pi) =
    f * (B / 2 + log (2 * Real.pi) / 4) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

variable [Nonempty I]

theorem Edge.Size.error_le {e : Edge S I} {P o : ℝ} (h : e.Size P o)
    (hP : 1 ≤ P) (ho : 0 ≤ o) (hH : 0 < e.H) :
    |e.error| ≤ 11 * (Fintype.card I : ℝ) * P ^ 2 * (o + 1) := by
  let f : ℝ := Fintype.card I
  have hf : 1 ≤ f := by unfold f; exact_mod_cast Fintype.card_pos (α := I)
  have hp : 0 ≤ P := zero_le_one.trans hP
  have hf0 : 0 ≤ f := zero_le_one.trans hf
  have hfP : 1 ≤ f * P := one_le_mul_of_one_le_of_one_le hf hP
  have hO : 1 ≤ o + 1 := le_add_of_nonneg_left ho
  have hh : |log e.H| ≤ P := by
    have hm : (1 : ℝ) ≤ e.H := by exact_mod_cast hH
    rw [abs_of_nonneg (log_nonneg hm)]
    exact (log_le_log (by positivity) (show (e.H : ℝ) ≤ 2 * e.H + 2 by linarith)).trans
      ((le_abs_self _).trans h.cutoff)
  have hpack : |packing e.d e.rate| ≤ (3 * (f * P)) * P := by
    rw [packing_linear, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hd : (e.d : ℝ) ≤ f * P := h.dimension
    exact mul_le_mul (by linarith) h.decay (abs_nonneg _) (by positivity)
  have hv : |2 * (e.h : ℝ) * mean e.logNorm| ≤ 2 * P * (f * P) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by gcongr; exact h.cells) h.normalization (abs_nonneg _) (by positivity)
  have hr : |f * (1 + e.extra * (log e.H + e.cap))| ≤ f * (1 + P * (o + 1) * (P + P)) := by
    rw [abs_mul, abs_of_nonneg hf0]
    apply mul_le_mul_of_nonneg_left _ hf0
    apply (abs_add_le _ _).trans
    rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul h.extra ((abs_add_le _ _).trans (add_le_add hh h.tangent))
      (abs_nonneg _) (by positivity))
  have hl : |2 * (e.d : ℝ) * log (2 * (e.H : ℝ) + 2)| ≤ 2 * (f * P) * P := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by gcongr; exact h.dimension) h.cutoff (abs_nonneg _) (by positivity)
  have hb : |e.B| ≤ f * P := h.coefficient
  unfold Edge.error
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hb ((abs_add_le _ _).trans (add_le_add hv hpack)))) hr))
    hl).trans
  change _ ≤ 11 * f * P ^ 2 * (o + 1)
  have h₁ : f ≤ f * P ^ 2 := le_mul_of_one_le_right hf0 (one_le_pow₀ hP)
  have h₂ : f * P ≤ f * P ^ 2 := by
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hP
  have h₃ : f * P ^ 2 ≤ f * P ^ 2 * (o + 1) := le_mul_of_one_le_right (by positivity) hO
  linarith

/-- In the notation of `Arch.System.edgeSize`, a common degree n
for the local factors gives degree 2n for the error. -/
theorem Edge.Size.window {e : Edge S I} {o C : ℝ} {x n : ℕ}
    (h : e.Size ((x : ℝ) ^ n) o) (hx : 1 ≤ x) (ho : 0 ≤ o) (hH : 0 < e.H)
    (hC : 22 ≤ C) :
    |e.error| ≤ C / 2 * (Fintype.card I * (x : ℝ) ^ (2 * n) * (o + 1)) := by
  apply (h.error_le (one_le_pow₀ (by exact_mod_cast hx)) ho hH).trans
  rw [pow_mul', mul_assoc 11, mul_assoc 11]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Colmez.Arch
