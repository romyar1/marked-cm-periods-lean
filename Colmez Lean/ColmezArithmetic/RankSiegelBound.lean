import ColmezArithmetic.RankSiegelCell

/-!
# The sharp mass estimate for the Siegel constant

The sum of the one-vector errors has the same order as the
rounding loss in N^k−1. The error inequality absorbs both before
the exponential is taken. This is the mass step of the argument
in Axiom Math, `New/Spanning/Unfolding/FillingAdmissible.lean`,
revision c578e9b1, lines 1085–1103 and 1160–1188.
-/

noncomputable section
open New New.Filling NumberField Real Finset
open scoped Classical
namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

include S in
theorem filling_places : 8 * numInfPlaces E ≤ 2 ^ 𝔰.ϱ := by
  have hb := S.thousand_le_b
  have hf := S.numInfPlaces_le_div
  have hh := S.half_pow_le_inv_pow_six
  rw [inv_pow,inv_pow] at hh
  have hh' : S.b ^ 6 ≤ (2 : ℝ)^𝔰.ϱ := (inv_le_inv₀ (by positivity) (by positivity)).mp hh
  have h₁ : 8 * (numInfPlaces E : ℝ) ≤ S.b := by linarith
  exact_mod_cast h₁.trans ((le_self_pow₀ S.one_le_b (by decide : 6 ≠ 0)).trans hh')

theorem pred_log_sharp {N : ℝ} (hN : 2 ≤ N) {k : ℕ} (hk : 0 < k) :
    k * log N - log (N^k - 1) ≤ 2/N := by
  have hp : N ≤ N ^ k := le_self_pow₀ (by linarith) hk.ne'
  have hn : 0 < N := by linarith
  have hq : 0 < N^k - 1 := by linarith
  rw [← log_pow, ← log_div (by positivity) hq.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

variable [WeilData E]

theorem adjusted_bound
    (he : ((𝔰.r - 𝔰.k : ℕ) : ℝ) * (2 / (2 : ℝ) ^ 𝔰.ϱ) +
      2 * (numInfPlaces E * (2 / (S.N : ℝ))) ≤ 2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    adjusted S * mass E 𝔰.r ≤
      (1 + S.b⁻¹ ^ 9) * ((S.N : ℝ) ^ 𝔰.k - 1) ^ numInfPlaces E * mass E 𝔰.k := by
  have hb := S.thousand_le_b
  have hn : (2 : ℝ) ≤ S.N := by exact_mod_cast S.N_prime.two_le
  have hk := S.thousand_mul_le_k
  have hk₀ : 0 < 𝔰.k := by omega
  have hkr : 𝔰.k ≤ 𝔰.r := by rw [rank_interval]; omega
  have hp : 0 < (S.N : ℝ)^𝔰.k - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith) hk₀.ne')
  have hM : log (mass E 𝔰.r) - log (mass E 𝔰.k) -
      (∑ i ∈ Ico 𝔰.k 𝔰.r, (numInfPlaces E : ℝ) *
        ((i + 1/2) * log (rootDiscr E) + log i.factorial - (i+1)*log (2*π))) ≤
      ((𝔰.r - 𝔰.k : ℕ) : ℝ) * (2 / (2 : ℝ)^𝔰.ϱ) := by
    rw [← sum_Ico_sub (fun i : ℕ ↦ log (mass E i)) hkr, ← sum_sub_distrib]
    refine le_trans (sum_le_sum (g := fun _ ↦ 2 / (2 : ℝ)^𝔰.ϱ) ?_) ?_
    · intro i hi
      have := (mem_Ico.mp hi).1
      exact (le_abs_self _).trans (abs_log_mass_ratio_sub_le E i 𝔰.ϱ (filling_places S) (by omega))
    · rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have ht := he.trans (le_log_one_add_of_nonneg (by positivity))
  have hN := mul_le_mul_of_nonneg_left (pred_log_sharp hn hk₀) (Nat.cast_nonneg (numInfPlaces E))
  have hN₀ : 0 ≤ (numInfPlaces E : ℝ) * (2 / S.N) := by positivity
  have := mass_pos E 𝔰.k
  have := mass_pos E 𝔰.r
  have := adjusted_pos S
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, adjusted_log]
  linarith only [ht,hN,hN₀,hM]

end Colmez.RankFilling
