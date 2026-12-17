import Colmez.Inertia
import Colmez.ThinEuler
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The last two comparisons in §11. The determinant is used through
the bound on its mean finite contribution per independent column. The
rank loss at the terminal prime has already been charged on both sides.
No limit in the CM field is taken in the analytic prime sum. -/

noncomputable section
open Filter Topology Asymptotics Finset SharedLean.CM
open scoped Real
namespace Colmez

def stirlingError (a : ℕ) : ℝ :=
  Real.log a.factorial / a - (Real.log a - 1)

theorem tendsto_stirlingError : Tendsto stirlingError atTop (𝓝 0) := by
  have hnat : Tendsto (fun a : ℕ => (a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop hnat
  have hl : Tendsto (fun a : ℕ => Real.log (a : ℝ) / a) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat
  have hc := (tendsto_const_nhds (x := Real.log 2)).div_atTop hnat
  have h := hs.add ((hc.add hl).const_mul (1 / 2 : ℝ))
  rw [add_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have ha' : (a : ℝ) ≠ 0 := by positivity
  simp only [stirlingError, Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero ha',
    Real.log_div ha' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

/-- A single choice of the parameters of §§3 and 7. The quantities named
`arch` and `finite` have been divided by the rank, and `charge` is mfb log N. -/
structure ImageWindow where
  a : ℕ
  Y : ℕ
  m : ℝ
  A : ℝ
  o : ℝ
  M : ℝ
  N : ℝ
  rd : ℝ
  L : ℝ
  arch : ℝ
  finite : ℝ
  archError : ℝ
  finiteError : ℝ
  charge : ℝ

namespace ImageWindow
variable (w : ImageWindow)
def scale : ℝ := w.m * w.A * w.a
def correction : ℝ :=
  (Real.log (w.M * w.rd / (2 * π)) + 15 / 2 * w.L) / w.m
def loss : ℝ := (w.archError + w.finiteError + 8 * w.charge) / w.scale

/-- The explicit inequalities entering the final comparison. Only the lower
end of the interval for the last split prime is used in this step. -/
structure Bounds (H d weight : ℝ) : Prop where
  hm : 0 < w.m
  ha : 0 < w.a
  hA : 0 < w.A
  ho : 0 < w.o
  hM : 0 < w.M
  hd : 0 < w.rd
  hY : 0 < w.Y
  ratio : (w.a : ℝ) = w.o * w.Y
  level : w.m * Real.log w.o + (w.m - 1) * Real.log (w.M * w.rd / (2 * π))
    - 15 / 2 * w.L ≤ Real.log w.N
  complexBound : w.arch ≤ w.m * w.A * (Real.log w.a.factorial +
    w.a * (Real.log w.M + (2 * H + Real.log (w.rd / d)))) -
    w.A * w.a * Real.log w.N + w.archError
  finiteBound : w.scale * weight - w.finiteError ≤ w.finite
  product : w.finite ≤ w.arch + 8 * w.charge

theorem compare {H d weight : ℝ} (hd : 0 < d) (h : w.Bounds H d weight) :
    weight - Real.log w.Y ≤ 2 * H - Real.log (d / (2 * π)) - 1 +
      stirlingError w.a + w.correction + w.loss := by
  have hm := h.hm
  have hA := h.hA
  have ha : (0 : ℝ) < w.a := Nat.cast_pos.mpr h.ha
  have hy : (0 : ℝ) < w.Y := Nat.cast_pos.mpr h.hY
  have hscale : 0 < w.scale := mul_pos (mul_pos hm hA) ha
  have hlog : Real.log w.a = Real.log w.o + Real.log w.Y := by
    rw [h.ratio, Real.log_mul h.ho.ne' hy.ne']
  have hπ : (2 : ℝ) * π ≠ 0 := by positivity
  have hmrd : w.M * w.rd ≠ 0 := mul_ne_zero h.hM.ne' h.hd.ne'
  have hlev := mul_le_mul_of_nonneg_left h.level (mul_pos hA ha).le
  have hb := h.complexBound
  rw [Real.log_div h.hd.ne' hd.ne'] at hb
  simp only [Real.log_div hmrd hπ, Real.log_mul h.hM.ne' h.hd.ne'] at hlev
  apply le_of_mul_le_mul_left _ hscale
  have hp := h.finiteBound.trans h.product
  unfold loss correction stirlingError
  rw [hlog, Real.log_div hd.ne' hπ, Real.log_div hmrd hπ,
    Real.log_mul h.hM.ne' h.hd.ne', mul_add, mul_div_cancel₀ _ hscale.ne']
  unfold scale at hp ⊢
  simp only [mul_add, mul_sub]
  field_simp
  linarith only [hp, hb, hlev]

end ImageWindow

def primeWeight (β : ℕ → ℕ → ℝ) (Y : ℕ) :=
  2 * ∑ p ∈ Nat.primesLE Y, exitWeight β p Y * Real.log p

/-- All three errors may vary with the fixed base field and mark. -/
structure ImageSequence (H d : ℝ) (β : ℕ → ℕ → ℝ) where
  samples : ℕ → ImageWindow
  valid : ∀ᶠ x in atTop, (samples x).Bounds H d (primeWeight β (samples x).Y)
  grows : Tendsto (fun x => (samples x).a) atTop atTop
  cutoff : Tendsto (fun x => (samples x).Y) atTop atTop
  levelError : Tendsto (fun x => (samples x).correction) atTop (𝓝 0)
  totalLoss : Tendsto (fun x => (samples x).loss) atTop (𝓝 0)

theorem sign_of_limits {H d z : ℝ} {β : ℕ → ℕ → ℝ} (hd : 0 < d)
    (seq : ImageSequence H d β)
    (h : Tendsto (fun Y => primeWeight β Y - Real.log Y) atTop
      (𝓝 (z - Real.eulerMascheroniConstant - 1))) :
    Real.log (d / (2 * π)) - Real.eulerMascheroniConstant + z ≤ 2 * H := by
  have hup := (((tendsto_const_nhds (x := 2 * H - Real.log (d / (2 * π)) - 1)).add
    (tendsto_stirlingError.comp seq.grows)).add seq.levelError).add seq.totalLoss
  have he := le_of_tendsto_of_tendsto (h.comp seq.cutoff) hup
    (seq.valid.mono fun x hx => (seq.samples x).compare hd hx)
  linarith

end Colmez
