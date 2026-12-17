import Lib.DiscreteSeries.Character.FormalDegree
import ColmezArithmetic.RankBesselSchur
import New.Spanning.Bessel.CutTailBound
import New.Spanning.Bessel.SchurBound
import New.Spanning.Frames.RealBandLimits

/-!
# A local Bessel system from a steep Harish-Chandra parameter

Adapted from Axiom Math, `New/Spanning/Bessel/FillingData.lean`,
lines 445–572 at revision c578e9b1 under Apache 2.0.
See `third_party/erh-totally-real` for attribution, license and notice.
-/
namespace Colmez.RankLocal
open New
open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Construct a real Bessel system with the prescribed discrete-series type. -/
lemma exists_besselSystem_of_isSteep
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]
    {X : Type} [Fintype X] {l : HCParam ε} {kw : ℕ → ℕ}
    {b B_steep : ℝ} {f A L₀ : ℕ} [NeZero f]
    {e_idx : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex}
    (h_steep : IsSteep l B_steep e_idx)
    (h_gap : l.HasLargeGap A) (h_deg_gap : 10 * 𝔰.r ^ 5 ≤ A)
    (h_abs : ∀ i : 𝔰.BesselIndex, |l i| ≤ (L₀ : ℤ))
    (h_u : ∀ u : Unit → 𝔰.κ → ℤ, IsHCParam (fun _ : Unit ↦ kw) 0 u →
      ∃ τ : X ⊕ Unit ≃ 𝔰.κ,
        (∀ j : 𝔰.κ, (toHCParam 1 (u ())).lowestKType j =
          if j = τ (Sum.inr ()) then (kw 1 : ℤ) else 0) ∧
        ∀ j : 𝔰.κ, |u () j| ≤ (L₀ : ℤ))
    (hB : 1 ≤ B_steep) (hb_steep : 3 * B_steep + (kw 1 : ℕ) ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) (h_rank_add : 𝔰.r + 𝔰.k + L₀ ≤ b ^ 3)
    (h_excess : 10 ^ 21 * ((𝔰.r + 𝔰.k) ^ 2 * (b ^ 3).log) ^ 3 ≤ A)
    (hb_large : 72 ≤ b) (hr : 67 ≤ 𝔰.r) (hL_le : 𝔰.r + L₀ + 1 ≤ b ^ 4)
    (hf : 3 * 𝔰.r ^ 3 * f ≤ A) (hL₀_pos : 1 ≤ L₀) (hL₀_le_sq : (L₀ : ℝ) ≤ b ^ 2)
    (h_schur_bnd : (𝔰.r + 1) ^ 4 * (L₀ + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ b ^ 5)
    (h_sizes : Floors.RealPlaceSizes 𝔰 (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b)
    (h_f_ge : 4000 * 𝔰.n ≤ f) :
    ∃ B : BesselSystem 𝔰 b f, IsDiscreteSeriesBessel B l kw := by
  have : IsHermitianInvolution 𝔰.J₁ := isHermitianInvolution_J₁
  have hb_one : 1 ≤ b := by linarith
  have hβ_large : 80 ≤ b ^ 3 := by nlinarith
  have h_eight_mul_r : 8 * (𝔰.r : ℝ) ≤ b := by
    have hn1 : (1 : ℝ) ≤ 𝔰.n := mod_cast 𝔰.ϱ.succ_pos
    calc 8 * (𝔰.r : ℝ) = 8 * 1 * 𝔰.r := by ring
      _ ≤ 8 * 𝔰.n * 𝔰.r := by gcongr
      _ ≤ b := hb_rank
  have hkr : 𝔰.k ≤ 𝔰.r := by
    change Fintype.card 𝔰.κ ≤ Fintype.card 𝔰.BesselIndex
    simp +arith
  have h_exp_add : 3 * (17 * (𝔰.r + 𝔰.k) ^ 2) + 61 * 𝔰.r ^ 2 ≤ 265 * 𝔰.r ^ 2 := by nlinarith
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  have h_deg : l.formalDegree = weylDimensionPoly l :=
    (Orbital.harish_chandra_degree_and_orbital
      (h_gap.mono (Nat.add_le_add_left h_deg_gap _))).1
  obtain ⟨u, hu⟩ : ∃ u : Unit → 𝔰.κ → ℤ, IsHCParam (fun _ : Unit ↦ kw) 0 u :=
    ⟨_, isHCParam_hcParameter 𝔰.κ _ 0⟩
  obtain ⟨rep, ⟨C, hC⟩, h_irred, h_cont, e, h_coef⟩ := exists_unitary_schur_rep hu
  have he : ‖e‖ = 1 := by
    have h_sq : ‖e‖ ^ 2 = 1 := by simpa using congrArg norm (h_coef 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h_sq
  obtain ⟨x, hx, h_volume⟩ : ∃ x : 𝔰.G₁, besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (b ^ (3 * (17 * (𝔰.r + 𝔰.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨τ, h_weight, h_abs_u⟩ := h_u u hu
    have hu_gap : (toHCParam 1 (u ())).HasLargeGap A := hu.hasGap () _
    obtain ⟨x, hx, h_period⟩ := h_steep.exists_stationary_point τ
      (ha := h_weight) (hB := hB) (hb := hb_steep) (hb_rank := hb_rank) (hl := h_gap)
      (hu := hu_gap) (hL := h_abs) (hK := h_abs_u) (hβ := hβ_large)
      (h_rank := h_rank_add) (h_excess := h_excess)
    refine ⟨x, hx, ?_⟩
    rw [pow_mul]
    exact besselBallVolume_le_of_period x h_cont.measurable h_gap (by positivity) h_coef h_period
  let I : Type := WeylIndex 𝔰.κ fun _ : Unit ↦ kw
  obtain ⟨c, F, hF_eq, hF_fix, h_tail⟩ : ∃ (c : ℝ) (F : C(𝔰.G₁, EuclideanSpace ℂ I)),
      (∀ y : 𝔰.G₁, F y = c • besselAverage l rep x e y) ∧
      convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair b f rep (FullOrCut.select F (besselCut b F)) :=
    exists_isCutPair_besselAverage h_gap h_abs f h_cont.measurable he.le h_volume hx
      (hb_large := hb_large) (hr := hr) (hm := h_exp_add) (hL_le := hL_le) (hf := hf)
  have hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P_b : ℝ) (hP : b ^ 5 ≤ P_b) :
      HasSchurBound F rep P_b (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P_b hF_fix
      (h_schur_bnd.trans hP)
  have h_const : l.formalDegree * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2) := by
    have h_denom : (1 : ℝ) ≤ 2 ^ (2 * 𝔰.ϱ + 1) *
        Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
        ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ (2 * 𝔰.ϱ + 1) := one_le_pow₀ one_le_two
      have h2 : (1 : ℝ) ≤ Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) :=
        one_le_pow₀ (one_le_two.trans Real.two_le_pi)
      have h3 : (1 : ℝ) ≤ ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ) :=
        Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have h_exp : 2 * 𝔰.r.choose 2 ≤ 4 * 𝔰.r ^ 2 := by
      rw [Nat.choose_two_right]
      have h_half : 2 * (𝔰.r * (𝔰.r - 1) / 2) ≤ 𝔰.r * (𝔰.r - 1) := Nat.mul_div_le _ 2
      have h_sq : 𝔰.r * (𝔰.r - 1) ≤ 𝔰.r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    calc l.formalDegree * 𝔰.scaledVolumeRatio
        ≤ (L₀ : ℝ) ^ (𝔰.r.choose 2) /
            (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
              ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) := by
          rw [h_deg]; exact weylDimensionPoly_mul_scaledVolumeRatio_le hL₀_pos h_abs
      _ ≤ (b ^ 2) ^ (𝔰.r.choose 2) := by
          grw [← h_denom, div_one, hL₀_le_sq]
      _ ≤ b ^ (4 * 𝔰.r ^ 2) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hb_one h_exp
  obtain ⟨J, h_band⟩ : ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ,
      HasLocalBounds b (besselCut b F) l.formalDegree J := by
    have h_coeff : ∫⁻ g : 𝔰.G₁, ‖Floors.quotientPairing F F g‖ₑ ^ 2 =
        .ofReal l.formalDegree⁻¹ * card I ^ 2 := by
      rw [← hF_norm]
      exact hF.lintegral_enorm_sq_integral_inner_translate h_gap h_tail.integrable hF_fix
    exact Floors.exists_hasLocalBounds_of_isCutBessel ⟨h_tail, h_sizes, h_irred⟩ h_deg_pos
      h_coeff.le h_const (fun _ hT ↦ (formalDegree_mul_volume_ball_le (b := b) h_gap h_abs
        hb_large hL_le hT).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hb_one
              (by have : 0 < 𝔰.r ^ 2 := sq_pos_of_pos (by simp [Shape.r]); omega))
            (by positivity))))
      h_f_ge
  refine ⟨{
      Index := I, besselFn := FullOrCut.select F (besselCut b F),
      deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
      irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := h_eight_mul_r,
      bandLimit := J, hasLocalBounds := h_band }, {
      deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
      exists_eq_besselAverage :=
        ⟨c, x, e, fun y ↦ ⟨integrable_besselIntegrand x h_cont.measurable h_gap y, hF_eq y⟩⟩,
      integral_dsKernel_mul := integral_dsKernel_mul_eq_of_convolve_eq hF h_gap hF_fix }⟩

end Colmez.RankLocal
