import Colmez.ScalesWindow

/-!
# The image sequence of §§3 and 11

The statements below use only eventual finite inequalities. The windows
need not be specified at small parameters, and the choices of fields,
levels and maps need not be compatible across the sequence.
-/

noncomputable section
namespace Colmez.Scales

open Filter Topology Real

namespace Stage
variable {Q n x : ℕ} {C f : ℝ} {w : ImageWindow} (h : Stage Q n x C f w)

include h

theorem arch_loss : |w.archError / w.scale| ≤
    C * (2 * C * ((D x : ℝ) * x ^ n / Y x) + C * (D x * L Q x / √(x : ℝ))) := by
  rw [abs_div, abs_of_pos h.scale_pos]
  apply (div_le_div_of_nonneg_right h.arch h.scale_pos.le).trans
  rw [mul_div_assoc, add_div]
  have ho : 1 ≤ w.o := by rw [h.o_eq]; exact_mod_cast (Y_pos x).trans_le h.oY
  exact mul_le_mul_of_nonneg_left (add_le_add (h.polynomial ho) h.short_source) h.hC

theorem finite_loss : |w.finiteError / w.scale| ≤
    C * ((1 + log (Y x)) ^ 2 / D x + 2 * C * ((D x : ℝ) * x ^ n / Y x)) := by
  rw [abs_div, abs_of_pos h.scale_pos]
  apply (div_le_div_of_nonneg_right h.finite h.scale_pos.le).trans
  rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ h.scale_pos.ne']
  have hy : (w.Y : ℝ) ≤ w.o := by rw [h.o_eq, h.cutoff]; exact_mod_cast h.oY
  exact mul_le_mul_of_nonneg_left (add_le_add (by rw [h.cutoff]) (h.polynomial hy)) h.hC

end Stage

/-- A family of windows obeying only the pointwise estimates. Neither
a convergence assertion nor an asymptotic error appears in this data. -/
structure Windows (H d : ℝ) (β : ℕ → ℕ → ℝ) where
  samples : ℕ → ImageWindow
  f : ℕ → ℝ
  Q : ℕ
  n : ℕ
  C : ℝ
  hQ : 0 < Q
  hC : 0 ≤ C
  valid : ∀ᶠ x in atTop, (samples x).Bounds H d (primeWeight β (samples x).Y)
  sizes : ∀ᶠ x in atTop, WindowSize Q n x C (f x) (samples x)

namespace Windows
variable {H d : ℝ} {β : ℕ → ℕ → ℝ} (u : Windows H d β)

theorem stages : ∀ᶠ x in atTop, Stage u.Q u.n x u.C (u.f x) (u.samples x) := by
  filter_upwards [u.valid, u.sizes, eventually_ge_atTop 1, log_x_le_L u.hQ,
    Y_le_o u.hQ] with x hv hs hx hl hy
  exact ⟨hs, u.hQ, u.hC, hx, hv.hA, hv.hM, hv.hd, hv.ho, hv.ratio, hl, hy⟩

theorem grows : Tendsto (fun x => (u.samples x).a) atTop atTop :=
  (tendsto_a u.hQ).congr' (u.sizes.mono fun _ h => h.weight.symm)

theorem cutoff : Tendsto (fun x => (u.samples x).Y) atTop atTop :=
  tendsto_Y.congr' (u.sizes.mono fun _ h => h.cutoff.symm)

theorem correction : Tendsto (fun x => (u.samples x).correction) atTop (𝓝 0) := by
  have h := (L_div_m u.hQ).const_mul (levelConstant u.C + 15 / 2)
  rw [mul_zero] at h
  exact squeeze_zero_norm' (u.stages.mono fun _ hs => hs.correction) h

theorem normalized_charge :
    Tendsto (fun x => (u.samples x).charge / (u.samples x).scale) atTop (𝓝 0) := by
  have h := (D_L_m_div_x u.hQ).const_mul (u.C * (levelConstant u.C + 2))
  rw [mul_zero] at h
  exact squeeze_zero_norm' (u.stages.mono fun _ hs => hs.normalized_charge) h

theorem arch_loss :
    Tendsto (fun x => (u.samples x).archError / (u.samples x).scale) atTop (𝓝 0) := by
  have h := (((D_pow_div_Y u.n).const_mul (2 * u.C)).add
    ((D_L_div_sqrt u.hQ).const_mul u.C)).const_mul u.C
  simp only [mul_zero, add_zero] at h
  exact squeeze_zero_norm' (u.stages.mono fun _ hs => hs.arch_loss) h

theorem finite_loss :
    Tendsto (fun x => (u.samples x).finiteError / (u.samples x).scale) atTop (𝓝 0) := by
  have h := (progression_loss.add ((D_pow_div_Y u.n).const_mul (2 * u.C))).const_mul u.C
  simp only [mul_zero, add_zero] at h
  exact squeeze_zero_norm' (u.stages.mono fun _ hs => hs.finite_loss) h

theorem loss : Tendsto (fun x => (u.samples x).loss) atTop (𝓝 0) := by
  have h := (u.arch_loss.add u.finite_loss).add (u.normalized_charge.const_mul 8)
  simpa only [ImageWindow.loss, add_div, mul_div_assoc, mul_zero, add_zero] using h

/-- The input to the comparison with the fixed-field prime sum. -/
def imageSequence : ImageSequence H d β :=
  ⟨u.samples, u.valid, u.grows, u.cutoff, u.correction, u.loss⟩

end Windows

/-- It suffices to choose a window separately at each sufficiently large
parameter. No global choice of samples at the small indices is required. -/
theorem imageSequence_exists {H d C : ℝ} {β : ℕ → ℕ → ℝ} {Q n : ℕ}
    (hQ : 0 < Q) (hC : 0 ≤ C)
    (h : ∀ᶠ x in atTop, ∃ (w : ImageWindow) (f : ℝ),
      w.Bounds H d (primeWeight β w.Y) ∧ WindowSize Q n x C f w) :
    Nonempty (ImageSequence H d β) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h
  choose w f hw using fun x => hx₀ (max x x₀) (le_max_right _ _)
  have he : ∀ᶠ x in atTop, (w x).Bounds H d (primeWeight β (w x).Y) ∧
      WindowSize Q n x C (f x) (w x) := by
    filter_upwards [eventually_ge_atTop x₀] with x hx
    simpa only [max_eq_left hx] using hw x
  exact ⟨(Windows.mk w f Q n C hQ hC (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)).imageSequence⟩

end Colmez.Scales
