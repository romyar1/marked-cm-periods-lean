import ColmezArithmetic.NewmanEuler
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Complex.Convex
import Lib.ClassField.HeckeL.EulerProduct

/-!
# Recovering the Euler product from its logarithmic derivative

The real limit at infinity fixes the multiplicative constant. This
avoids a choice of branch for the logarithm of a Hecke L-function.
-/
noncomputable section
open Filter Topology NumberField New
open scoped Classical
namespace Colmez
variable {G : Type*} [Group G] [Fintype G]

theorem FrobeniusData.artinExp_limit (D : FrobeniusData G) (u : G → ℂ) :
    Tendsto (fun x : ℝ => D.artinExp u x) atTop (𝓝 1) := by
  have ht := LSeries.tendsto_atTop ((D.artinLog_abscissa_le u).trans_lt (EReal.coe_lt_top _))
  have hz : artinLogCoeff (D.coeff u) 1 = 0 := by simp [artinLogCoeff]
  simpa only [hz, Complex.exp_zero, artinExp] using ht.cexp

theorem FrobeniusData.artinExp_of_logDeriv (D : FrobeniusData G) (u : G → ℂ)
    {L : ℂ → ℂ} (hd : Differentiable ℂ L) (hn : ∀ s : ℂ, 1 < s.re → L s ≠ 0)
    (he : ∀ s : ℂ, 1 < s.re → logDeriv L s = -LSeries (eulerCoeff (D.coeff u)) s)
    (ht : Tendsto (fun x : ℝ => L x) atTop (𝓝 1)) :
    ∀ s : ℂ, 1 < s.re → L s = D.artinExp u s := by
  let S := {s : ℂ | 1 < s.re}
  have hD : DifferentiableOn ℂ (D.artinExp u) S := by
    intro z hz
    have hv := LSeries_hasDerivAt (s := z)
      ((D.artinLog_abscissa_le u).trans_lt (EReal.coe_lt_coe_iff.mpr hz))
    exact hv.cexp.differentiableAt.differentiableWithinAt
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hde : Set.EqOn (logDeriv L) (logDeriv (D.artinExp u)) S :=
    fun z hz => (he z hz).trans (D.artinExp_logDeriv u hz).symm
  obtain ⟨a,_,ha⟩ := (logDeriv_eqOn_iff hd.differentiableOn hD hS
    (convex_halfSpace_re_gt 1).isPreconnected (fun _ _ => Complex.exp_ne_zero _) hn).mp hde
  have hx : Tendsto (fun x : ℝ => L x) atTop (𝓝 (a * 1)) := by
    apply ((D.artinExp_limit u).const_mul a).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x h
    exact (ha (show (x : ℂ) ∈ S from h)).symm
  have h1 := tendsto_nhds_unique hx ht
  rw [mul_one] at h1
  subst a
  simp only [one_smul] at ha
  exact fun _ h => ha h

theorem eulerProd_limit {F : Type} [Field F] [NumberField F] {a : FinPlace F → ℂ}
    (ha : ∀ v, ‖a v‖ ≤ 1) : Tendsto (eulerProd a) atTop (𝓝 1) := by
  let t (x : ℝ) (v : FinPlace F) := Complex.log (1 + -(a v * v.q ^ (-x : ℂ)))
  have hs : Summable fun v : FinPlace F => 2 * (v.q : ℝ) ^ (-(2 : ℝ)) :=
    ((summable_absNorm_rpow (K := F) (by norm_num : (1 : ℝ) < 2)).comp_injective
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
  have hb : ∀ᶠ x : ℝ in atTop, ∀ v, ‖t x v‖ ≤ 2 * (v.q : ℝ) ^ (-(2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx v
    exact norm_log_one_add_neg_mul_cpow_le_of_norm_le_one ha (by norm_num) hx v
  have hf (v : FinPlace F) : Tendsto (fun x : ℝ => t x v) atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ => 2 * (v.q : ℝ) ^ (-x)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_atBot_of_base_gt_one (v.q : ℝ) (by exact_mod_cast v.one_lt_q)).comp
          tendsto_neg_atTop_atBot).const_mul 2
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact norm_log_one_add_neg_mul_cpow_le_of_norm_le_one ha hx le_rfl v
  have h := (tendsto_tsum_of_dominated_convergence hs hf hb).neg.cexp
  simp only [tsum_zero, neg_zero, Complex.exp_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (eulerProd_eq_exp_neg_tsum_log_of_norm_le_one ha hx).symm

end Colmez
