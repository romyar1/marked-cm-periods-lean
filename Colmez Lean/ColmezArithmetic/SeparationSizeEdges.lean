import ColmezArithmetic.SeparationSizeDiagram

/-!
# Reduction of the archimedean edge allowance to three profile bounds

The cap uses the height components of the fixed original type. The
extra weight is at most x^17 times the short weight, so the full edge
cutoff has logarithm bounded by x. No uniform bound on separate
archimedean norms of the primitive vacuum is required.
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

theorem cap_upper (A : CMModel (ω.comp j) S) (D : Budget a) :
    ∀ᶠ x : ℕ in atTop, |cap a A D x| ≤ (x : ℝ) ^ 2 := by
  filter_upwards [archSize a.Q_pos, level_root_small a.Q_pos D.C,
    (tendsto_L a.Q_pos).eventually (eventually_ge_atTop
      ((∑ k, |2 * A.C.part A.D k|) + |log (rootDiscr E)|))] with x h hr hc
  rw [abs_of_nonneg (cap_nonneg A D x), cap]
  have hx : (243 : ℝ) ≤ x := by exact_mod_cast h.large
  nlinarith [h.upper]

theorem extra_upper (s : a.Stage x) (hx : 8 ≤ x) (h : ArchSize a.Q x)
    {r : ℕ} (hr : r < m x) :
    (s.diagram hx).extra (Fintype.card (Rows x (r + 1))) ≤ x ^ 17 * o a.Q x := by
  have hR := (height_upper hx).trans ((Nat.pow_le_pow_right h.pos
    (by decide : 48 ≤ 400)).trans (h.lower.trans h.short))
  have he : o a.Q x + 4 * R x ^ 8 ≤ x * o a.Q x := by nlinarith
  change _ ^ 2 * (o a.Q x + 4 * R x ^ 8) ≤ _
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (rows_upper hx hr) 2) he).trans_eq ?_
  rw [← mul_assoc, ← pow_mul, ← pow_succ]

theorem cutoff_upper (s : a.Stage x) (hx : 8 ≤ x) (h : ArchSize a.Q x)
    {r : ℕ} (hr : r < m x) :
    |log (2 * ((↑(Scales.a a.Q x + (s.diagram hx).extra
      (Fintype.card (Rows x (r + 1))) + 1 : ℕ)) : ℝ) + 2)| ≤ x := by
  have hy := (Nat.pow_le_pow_right h.pos (by decide : 17 ≤ 400)).trans h.lower
  have he := (s.extra_upper hx h hr).trans (Nat.mul_le_mul_right _ hy)
  rw [mul_comm (Y x), o_mul_Y] at he
  have h₁ : 2 * (Scales.a a.Q x + (s.diagram hx).extra
      (Fintype.card (Rows x (r + 1))) + 1) + 2 ≤ Scales.a a.Q x ^ 2 := by
    nlinarith [h.weight_large]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using h.log_small a.Q_pos h₁

/-- The only size inputs left for a profile. The normalization is a
bound on the mean, over all complex embeddings, of its logarithm. -/
structure Profile.Small {s : a.Stage x} {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} (p : s.Profile M B) (D : Budget a) : Prop where
  coefficient : ∀ r < m x, |p.cost r| ≤ s.f * (x : ℝ) ^ (D.n / 2)
  normalization : ∀ r < m x, |Arch.mean (p.vacuum r)| ≤ s.f * (x : ℝ) ^ (D.n / 2)
  decay : ∀ r < m x, |log (1 - exp (-p.rate r / 4))| ≤ (x : ℝ) ^ (D.n / 2)

theorem smallEdges (A : CMModel (ω.comp j) S) (D : Budget a) (hn : 34 ≤ D.n) :
    ∀ᶠ x in atTop, ∀ (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)
      (M : MarkedSplitting ω j τ s.field) (B : CMModel (ω.comp M.ι) (s.field.induce S))
      (g : B.Fock) (p : s.Profile M B), p.Small D → s.SmallEdges hx l M B g A D p := by
  filter_upwards [archSize a.Q_pos, cap_upper A D] with x h hc s hx l M B g p hp r hr
  have ht : 17 ≤ D.n / 2 := by omega
  have hm : (Fintype.card (Rows x (r + 1) × Rows x r) : ℝ) ≤ (x : ℝ) ^ (D.n / 2) := by
    rw [Fintype.card_prod]
    have hu := Nat.mul_le_mul (rows_upper hx hr) (rows_upper hx hr.le)
    rw [← pow_add] at hu
    exact h.budget_nat hu (by omega)
  refine ⟨hm, ?_, hp.coefficient r hr, hp.normalization r hr, hp.decay r hr,
    (s.cutoff_upper hx h hr).trans (h.budget_one (by omega)),
    hc.trans (h.budget (by omega)), ?_⟩
  · change (Fintype.card (InfinitePlace s.L × Rows x (r + 1) × Rows x r) : ℝ) ≤ _
    rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  · apply (Nat.cast_le.mpr (s.extra_upper hx h hr)).trans
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul (h.budget ht) (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg _) (by positivity)

end Colmez.ChosenBottom.Stage
