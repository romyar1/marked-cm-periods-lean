import Colmez.ScalesBounds

/-!
# From the parameter sizes to an image sequence

Here C and n are fixed as x varies. In the estimates of §§7–9, a fixed
power of x absorbs the rank parameters, logarithms of the levels and
the polynomial bounds for class counts. The extra boxes at short marks
contribute a factor o, and the two digit losses at the good primes
contribute a factor Y. The other two errors are kept separately, namely
the short source and the primes discarded in the progression.
-/

noncomputable section
namespace Colmez.Scales

open Filter Topology Real
open scoped Real

/-- The upper endpoint in §3 and the raw error allowances. The lower
endpoint comes from the finite comparison in `ImageWindow.Bounds`. -/
structure WindowSize (Q n x : ℕ) (C f : ℝ) (w : ImageWindow) : Prop where
  rank : w.m = m x
  weight : w.a = a Q x
  cutoff : w.Y = Y x
  logWeight : w.L = L Q x
  f_nonneg : 0 ≤ f
  thin : f ≤ C * D x * w.A
  root : |log w.rd| ≤ C * log x
  auxiliary : log w.M ∈ Set.Icc (20 * w.L) (22 * w.L)
  terminal : 1 ≤ w.N
  upper : log w.N ≤ w.m * log w.o + (w.m - 1) * log (w.M * w.rd / (2 * π)) -
    15 / 2 * w.L + √w.L
  charge : w.charge = w.m * f * b Q x * log w.N
  arch : |w.archError| ≤ C * (w.m * f * x ^ n * (w.o + 1) + f * w.a * log x)
  finite : |w.finiteError| ≤ C * (w.scale * ((1 + log w.Y) ^ 2 / D x) +
    w.m * f * x ^ n * (w.o + w.Y))

/-- Additional elementary inequalities that hold after dropping a
finite initial segment. -/
structure Stage (Q n x : ℕ) (C f : ℝ) (w : ImageWindow) : Prop extends WindowSize Q n x C f w where
  hQ : 0 < Q
  hC : 0 ≤ C
  hx : 1 ≤ x
  hA : 0 < w.A
  hM : 0 < w.M
  hrd : 0 < w.rd
  ho : 0 < w.o
  ratio : (w.a : ℝ) = w.o * w.Y
  logx : log x ≤ L Q x
  oY : Y x ≤ o Q x

def levelConstant (C : ℝ) := (22 + C) + |log (2 * π)|

namespace Stage

variable {Q n x : ℕ} {C f : ℝ} {w : ImageWindow} (h : Stage Q n x C f w)

include h

theorem m_one : 1 ≤ w.m := by rw [h.rank]; exact_mod_cast m_pos x

theorem L_ge : 1 ≤ w.L := by rw [h.logWeight]; exact L_one h.hQ x

theorem a_pos : 0 < (w.a : ℝ) := by
  rw [h.weight, a]
  exact Nat.cast_pos.mpr (Nat.mul_pos h.hx (b_pos h.hQ x))

theorem scale_pos : 0 < w.scale :=
  mul_pos (mul_pos (zero_lt_one.trans_le h.m_one) h.hA) h.a_pos

theorem o_eq : w.o = o Q x := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Y_pos x).ne' : (Y x : ℝ) ≠ 0)
  rw [← Nat.cast_mul, o_mul_Y, ← h.weight, h.ratio, h.cutoff]

theorem log_o : log w.o ≤ 2 * w.L := by
  have hy : (1 : ℝ) ≤ w.Y := by rw [h.cutoff]; exact_mod_cast Y_pos x
  have ha : w.o ≤ w.a := h.ratio ▸ le_mul_of_one_le_right h.ho.le hy
  apply (log_le_log h.ho ha).trans
  rw [h.weight, a, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (show 0 < x from h.hx).ne')
    (Nat.cast_ne_zero.mpr (b_pos h.hQ x).ne'), h.logWeight]
  change log x + L Q x ≤ _
  linarith [h.logx]

theorem level : |log (w.M * w.rd / (2 * π))| ≤ levelConstant C * w.L := by
  have hL := h.L_ge
  have hM := h.auxiliary
  have hmp : 0 ≤ log w.M := le_trans (by linarith : 0 ≤ 20 * w.L) hM.1
  have hd : |log w.rd| ≤ C * w.L := by
    rw [h.logWeight]
    exact h.root.trans (mul_le_mul_of_nonneg_left h.logx h.hC)
  rw [log_div (mul_pos h.hM h.hrd).ne' (by positivity), log_mul h.hM.ne' h.hrd.ne',
    levelConstant, add_mul, add_mul]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hd)) ?_
  · rw [abs_of_nonneg hmp]
    exact hM.2
  · exact le_mul_of_one_le_right (abs_nonneg _) hL

theorem correction : |w.correction| ≤ (levelConstant C + 15 / 2) * (L Q x / m x) := by
  have hL := h.L_ge
  have hm := h.m_one
  rw [ImageWindow.correction, abs_div, abs_of_pos (zero_lt_one.trans_le hm),
    ← h.rank, ← h.logWeight, ← mul_div_assoc, add_mul]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h.level ?_))
    (zero_le_one.trans hm)
  exact le_of_eq (abs_of_nonneg (by positivity))

theorem log_N : log w.N ≤ (levelConstant C + 2) * w.m * w.L := by
  have hL := h.L_ge
  have hm := h.m_one
  have hC := h.hC
  have ht : 0 ≤ levelConstant C := by unfold levelConstant; positivity
  have hu : √w.L ≤ w.L := by nlinarith [Real.sq_sqrt (zero_le_one.trans hL)]
  have hv := mul_le_mul_of_nonneg_left h.log_o (zero_le_one.trans hm)
  have hw := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.level) (sub_nonneg.mpr hm)
  linarith only [h.upper, hu, hv, hw, mul_nonneg ht (zero_le_one.trans hL), hL]

theorem normalized_charge :
    |w.charge / w.scale| ≤ C * (levelConstant C + 2) * (D x * L Q x * m x / x) := by
  have hx : (0 : ℝ) < x := Nat.cast_pos.mpr h.hx
  have hA := h.hA
  have hm := zero_lt_one.trans_le h.m_one
  have hb : 0 < (b Q x : ℝ) := Nat.cast_pos.mpr (b_pos h.hQ x)
  have hf := h.f_nonneg
  have hN := log_nonneg h.terminal
  have hc := h.hC
  have hcost : w.charge / w.scale = (f / w.A) * log w.N / x := by
    rw [h.charge, ImageWindow.scale, h.weight, a, Nat.cast_mul]
    field_simp
  rw [hcost, abs_of_nonneg (by positivity), ← h.logWeight, ← h.rank]
  have hfA : f / w.A ≤ C * D x := (div_le_iff₀ hA).mpr h.thin
  apply (div_le_div_of_nonneg_right (mul_le_mul hfA h.log_N hN (by positivity)) hx.le).trans_eq
  ring

theorem polynomial {z : ℝ} (hz : z ≤ w.o) :
    w.m * f * x ^ n * (w.o + z) / w.scale ≤ 2 * C * ((D x : ℝ) * x ^ n / Y x) := by
  have hm := zero_lt_one.trans_le h.m_one
  have hA := h.hA
  have ho := h.ho
  have hy : (0 : ℝ) < Y x := Nat.cast_pos.mpr (Y_pos x)
  have hf := h.f_nonneg
  have hc := h.hC
  have ht : w.m * f * x ^ n * (w.o + z) ≤
      w.m * (C * D x * w.A) * x ^ n * (2 * w.o) := by
    refine (mul_le_mul_of_nonneg_left (show w.o + z ≤ 2 * w.o by linarith)
      (by positivity)).trans ?_
    gcongr
    exact h.thin
  apply (div_le_div_of_nonneg_right ht h.scale_pos.le).trans_eq
  rw [ImageWindow.scale, h.ratio, h.cutoff]
  field_simp

theorem short_source :
    f * w.a * log x / w.scale ≤ C * (D x * L Q x / √(x : ℝ)) := by
  have hA := h.hA
  have ha := h.a_pos
  have hf := h.f_nonneg
  have hc := h.hC
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h.hx
  have hm := zero_lt_one.trans_le h.m_one
  have hL := L_one h.hQ x
  have hl := log_natCast_nonneg x
  have he : f * w.a * log x / w.scale = f / w.A * log x / w.m := by
    rw [ImageWindow.scale]
    field_simp
  rw [he, ← mul_div_assoc]
  have hfA : f / w.A ≤ C * D x := (div_le_iff₀ hA).mpr h.thin
  apply (div_le_div_of_nonneg_right (mul_le_mul hfA h.logx hl (by positivity)) hm.le).trans
  rw [h.rank, mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (m_bounds hx).1

end Stage
end Colmez.Scales
