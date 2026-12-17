import ColmezArithmetic.FixedMixed

/-!
# Repeated addition in each block

The cube comparison can be applied on the original disc to any two
integral scalar multiples in the same block. This gives both the
p-scaling comparison and the difference used after adjunction.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries

variable {σ K : Type} [DecidableEq σ] [NormedField K] [IsUltrametricDist K]
    {F G F' G' : MvPowerSeries σ K} {r s : σ → ℕ} {a b t : K}

omit [DecidableEq σ] [IsUltrametricDist K] in
theorem Integral.one : Integral (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split <;> simp

omit [DecidableEq σ] [IsUltrametricDist K] in
theorem Equivalent.refl (F : MvPowerSeries σ K) : Equivalent F F :=
  ⟨1, by simp, Integral.one, (one_mul _).symm⟩

omit [DecidableEq σ] in
theorem Equivalent.mul (h : Equivalent F G) (h' : Equivalent F' G') :
    Equivalent (F * F') (G * G') := by
  obtain ⟨U, hU, hu, rfl⟩ := h
  obtain ⟨V, hV, hv, rfl⟩ := h'
  exact ⟨U * V, by simp [hU, hV], hu.mul hv, mul_mul_mul_comm ..⟩

def BlockAdd (r : σ → ℕ) (F : MvPowerSeries σ K) : Prop :=
  ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    Equivalent (scale r (x + y) F) (scale r x F * scale r y F)

omit [DecidableEq σ] [IsUltrametricDist K] in
@[simp] theorem scale_one (r : σ → ℕ) (F : MvPowerSeries σ K) : scale r 1 F = F := by
  ext d
  simp [coeff_scale]

omit [DecidableEq σ] in
theorem BlockAdd.nat (h : BlockAdd r F) (p : ℕ) (hp : 0 < p) :
    Equivalent (scale r (p : K) F) (F ^ p) := by
  induction p, hp using Nat.le_induction with
  | base => simp only [Nat.cast_one, scale_one, pow_one]; exact .refl _
  | succ n hn ih =>
    rw [Nat.cast_succ, pow_succ]
    have h' := h n 1 (IsUltrametricDist.norm_natCast_le_one K n) (by simp)
    rw [scale_one] at h'
    exact h'.trans (ih.mul (.refl _))

/-- The two scalar addition comparisons and one real adjunction
comparison suffice for the mixed estimate. -/
theorem BlockAdd.mixed (hr : BlockAdd r F) (hs : BlockAdd s F) (hF : F.constantCoeff = 1)
    (p : ℕ) (hp : 0 < p) (hp₀ : 0 < ‖(p : K)‖) (hp₁ : ‖(p : K)‖ < 1)
    (htp : ‖t‖ ≤ ‖(p : K)‖) (htd : ‖t‖ ≤ ‖a - b‖)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hadj : Equivalent (scale r a F) (scale s b F)) :
    Integral (scale r t F) := by
  have hd : ‖a - b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by simpa using hb))
  have hadd := hr b (a - b) hb hd
  rw [add_sub_cancel] at hadd
  exact mixed_integral r s hF hp₀ hp₁ htp htd
    ((hr.nat p hp).trans (hs.nat p hp).symm) hadj hadd

end Colmez.Local.Fixed
