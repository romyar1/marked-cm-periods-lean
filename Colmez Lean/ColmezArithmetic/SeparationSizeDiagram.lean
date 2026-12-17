import ColmezArithmetic.SeparationSize

/-!
# The diagram and the short source of every sufficiently large stage

All constants are uniform in the field at a stage and in the three
primes. The exponent and coefficient conditions are independent of the
CM field, although the threshold in x is allowed to depend on it.
-/

noncomputable section
open NumberField SharedLean.CM Finset Real Filter
open scoped Classical
set_option exponentiation.threshold 500
set_option maxRecDepth 4096

namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}

/-- Once x dominates the two fixed factors, the same exponent works
for the field degree and the different multiple. -/
theorem polynomial_data (a : ChosenBottom S ((ω.comp j).comp τ)) :
    ∀ᶠ x in atTop, modulus (a := a) (x := x) ≤ x ^ 46 ∧
      ∀ s : a.Stage x, s.f ≤ x ^ 46 := by
  filter_upwards [eventually_ge_atTop ((discr a.F).natAbs * a.Q),
    eventually_ge_atTop (Fintype.card (InfinitePlace a.F) * a.Q),
    eventually_ge_atTop 243, marks_count] with x hd hf hx hc
  rw [modulus, q, ← mul_assoc, pow_succ']
  refine ⟨Nat.mul_le_mul hd (T_upper hx), fun s => ?_⟩
  have h := (s.marks hc).2.2
  rw [mul_assoc _ (Scales.D x), hc] at h
  exact h.trans (Nat.mul_le_mul hf (T_upper hx))

theorem source_bound (D : Budget a) (hC : 1800 ≤ D.C) :
    ∀ᶠ x in atTop, ∀ s : a.Stage x,
      |s.sourceCost| ≤ D.C * (s.f * (Scales.a a.Q x : ℝ) * log x) := by
  filter_upwards [polynomial_data a, archSize a.Q_pos, marks_count] with x hp h hc s
  have hx := h.large
  have h₁ : 0 < modulus (a := a) (x := x) :=
    Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero a.F)) (q_pos a.Q_pos x)
  have h₂ : 0 < s.f := (T_pos x).trans_le (s.marks hc).2.1
  have hk := k_bounds (show 4 ≤ x by omega)
  have ha : A x ≤ s.f := by rw [← s.long_card hc]; exact card_le_univ _
  have hw : k x ≤ Scales.a a.Q x :=
    hk.2.trans ((Nat.pow_le_pow_right h.pos (by decide : 6 ≤ 400)).trans h.weight)
  apply (Arch.short_size (by omega : 2 ≤ x) h₁ h₂ ((show 0 < x by omega).trans_le hk.1)
    hp.1 (hp.2 s) (hk.2.trans (Nat.pow_le_pow_right h.pos (by decide))) ha hw).trans
  exact mul_le_mul_of_nonneg_right (by norm_num; linarith)
    (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))

private theorem boxes_upper (s : a.Stage x) (hx : 8 ≤ x) :
    (s.diagram hx).boxes (rankMax x - 1) ≤ s.f * x ^ 65 := by
  change s.f * (rankMax x - 1) ^ 2 * (2 * R x ^ 8) ≤ _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (x ^ 8) ^ 2 * (x * x ^ 48) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (rank_bound hx)) 2)
        (Nat.mul_le_mul (by omega) (height_upper hx))
    _ = x ^ 65 := by rw [← pow_mul, ← pow_succ', ← pow_add]

private theorem levels_upper (D : Budget a) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (l : s.Levels),
      |log ((l.p₀ * l.p₁ : ℕ) : ℝ)| ≤ (x : ℝ) ^ 2 ∧ |log (l.N : ℝ)| ≤ (x : ℝ) ^ 4 := by
  filter_upwards [D.regular, archSize a.Q_pos, level_root_small a.Q_pos D.C,
    levelEndpoint_bounds a.Q_pos] with x hreg h hr he s l
  have hx : (243 : ℝ) ≤ x := by exact_mod_cast h.large
  have hL := h.upper
  have hL' := L_one a.Q_pos x
  have hu := (he _ _ (Nat.mul_pos l.first.prime.pos l.second.prime.pos)
    (SharedLean.CM.rootDiscr_pos s.L) l.product_log ((hreg.root s).trans hr)).2
  have hs : √(Scales.L a.Q x) ≤ x := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [abs_of_nonneg (log_natCast_nonneg _), abs_of_nonneg (log_natCast_nonneg _)]
  constructor
  · nlinarith [l.product_log.2]
  · have hx₃ : (x : ℝ) ≤ (x : ℝ) ^ 3 := h.budget_one (by decide)
    have hxx := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (x : ℝ) ^ 3)
    nlinarith [l.terminal_log.2]

/-- All nine clauses of the diagram bound, including the actual number
of restrictive boxes and the radius of the class codes. -/
theorem smallDiagram (D : Budget a) (hn : 150 ≤ D.n) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels),
      s.SmallDiagram hx l D := by
  filter_upwards [polynomial_data a, archSize a.Q_pos, levels_upper D] with x hp h hl s hx l
  have ht : 50 ≤ D.n / 3 := by omega
  have hweight : Scales.a a.Q x ≤ Scales.a a.Q x ^ 2 := Nat.le_self_pow (by decide) _
  have hboxes := boxes_upper s hx
  have hlog : (s.diagram hx).boxes (rankMax x - 1) ≤ Scales.a a.Q x ^ 2 := by
    apply hboxes.trans
    apply (Nat.mul_le_mul_right _ (hp.2 s)).trans
    rw [← pow_add]
    exact (Nat.pow_le_pow_right h.pos (by decide : 46 + 65 ≤ 400)).trans (h.weight.trans hweight)
  refine ⟨one_le_pow₀ h.pos_real, ?_, ?_, (hl s l).1.trans (h.budget (by omega)),
    (hl s l).2.trans (h.budget (by omega)), ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [(s.grid hx).1] at hr
    exact h.budget_nat (rows_upper hx hr) (by omega)
  · intro r hr
    rw [(s.grid hx).1] at hr
    have hr' := class_radius_upper hx (hp.2 s) (rows_upper hx hr.le) hp.1
    have h₁ := (h.log_small a.Q_pos (hr'.trans (h.weight.trans hweight))).trans
      (h.budget_one (n := D.n / 3) (by omega))
    simpa only [f, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using h₁
  · exact (h.weight_log a.Q_pos (rows_upper hx (Nat.zero_le _))).trans (h.budget_one (by omega))
  · exact h.budget_nat (height_upper hx) (by omega)
  · rw [← pow_mul]
    exact (Nat.cast_le.mpr hboxes).trans (by
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (h.budget (by omega)) (Nat.cast_nonneg _))
  · exact (h.log_small a.Q_pos hlog).trans (h.budget_one (by omega))

end Colmez.ChosenBottom.Stage
