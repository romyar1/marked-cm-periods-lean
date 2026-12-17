import ColmezArithmetic.RankStageSign
import New.Spanning.Unfolding.Climbing

/-!
# Unitary Schur modules and Weyl volume bounds

Adapted from Axiom Math, `New/Spanning/Bessel/FillingData.lean`,
lines 83–208, 231–322 and 422–443 at revision c578e9b1 under Apache 2.0.
See `third_party/erh-totally-real` for attribution, license and notice.
Only the general representation and volume arguments are needed here.
-/
namespace Colmez.RankLocal
open New
open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

/-- The Schur matrices of weight `w`, written in an orthonormal basis for their Gram form, give a
continuous unitary representation of U(n), with n = `𝔰.κ`, which is conjugate to the transposed
Schur matrices of transposes and is irreducible: only scalars commute with it. If `u` is the
Harish-Chandra parameter of the weight `w`, then `dsCoeff`, the coefficient attached to `u`, is a
diagonal matrix coefficient of it, seen as operators by `besselValueRep`. -/
lemma exists_unitary_schur_rep {𝔰 : Shape} {w : Unit → ℕ → ℕ} {u : Unit → HCParam (n := 𝔰.κ) 1}
    (hu : IsHCParam w 0 u) :
    ∃ rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ,
      -- (a) `rep` is conjugate to the transposed Schur matrices of the transposes
      (∃ C : (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)ˣ, ∀ h : U 1,
        C.val * (rep h).val = (schur w fun _ : Unit ↦ h.val.valᵀ)ᵀ * C.val) ∧
      -- (b) only scalars commute with `rep`
      (∀ M : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
        (∀ h : U 1, Commute M (rep h).val) → M ∈ Set.range (scalar (WeylIndex 𝔰.κ w))) ∧
      -- (c) continuity
      Continuous rep ∧
      -- (d) `dsCoeff` is a diagonal matrix coefficient
      ∃ v : EuclideanSpace ℂ (WeylIndex 𝔰.κ w), ∀ k : U 1,
        inner ℂ v ((besselValueRep rep k).val v) = (u ()).dsCoeff k := by
  -- Write the positive definite Gram matrix as `star B * B` and conjugate the Schur matrices by
  -- `B`: adjointness for the Gram form becomes adjointness for the standard form.
  obtain ⟨_, ⟨B, rfl⟩, h_gram⟩ : ∃ b : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
      IsUnit b ∧ weylGramOver = star b * b :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp weylGramOver_posDef.isStrictlyPositive
  let φ :=
    MulSemiringAction.toAlgEquiv ℂ (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) (toConjAct B)
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) : φ A = B.val * A * B.val⁻¹ := by
    simp [φ, units_smul_def]
  have h_unitary (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      φ (schur w fun _ : Unit ↦ g.val.val) ∈ unitaryGroup (WeylIndex 𝔰.κ w) ℂ := by
    -- The Schur matrix of a unitary `g` keeps the Gram form.
    have h_form : (schur w fun _ : Unit ↦ g.val.val)ᴴ *
        (weylGramOver * schur w fun _ : Unit ↦ g.val.val) = weylGramOver (R := ℂ) := by
      simpa [← U.inv_val_eq_conjTranspose] using GL.schur_conjTranspose_weylGram_schur .refl
        (κ := w) (fun _ : Unit ↦ g.val.val) (fun _ : Unit ↦ g.val.val)
    rw [mem_unitaryGroup_iff', hφ]
    simpa [h_gram, star_eq_conjTranspose, conjTranspose_nonsing_inv, mul_assoc] using
      congrArg (fun A ↦ B.valᴴ⁻¹ * A * B.val⁻¹) h_form
  let rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ :=
    .mk' (fun g ↦ ⟨φ (schur w fun _ : Unit ↦ g.val.val), h_unitary g⟩) (by simp [schur_mul_left])
  refine ⟨rep, ⟨star B, fun g ↦ ?_⟩, fun M hM ↦ ?_, ?_,
    .toLp 2 (B.val *ᵥ highestVector w u), fun k ↦ ?_⟩
  · -- `star B = weylGramOver * B⁻¹`, so this is adjointness for the Gram form.
    have h_adjoint : (weylGramOver * schur w fun _ : Unit ↦ g.val.val) =
        (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * weylGramOver := weylGramOver_mul_schur (R := ℂ) _
    rw [h_gram] at h_adjoint
    simp [rep, hφ, ← mul_assoc, h_adjoint]
  · -- Schur's lemma for `φ.symm M`.
    obtain ⟨c, hc⟩ : φ.symm M ∈ Set.range (scalar (WeylIndex 𝔰.κ w)) :=
      mem_range_scalar_of_commute_schur fun g hg ↦ by
        simpa [rep] using! (hM (U.of isUnit_one (g ()) (by simp [hg]))).map φ.symm
    exact ⟨c, (φ.commutes c).symm.trans (φ.eq_symm_apply.mp hc)⟩
  · refine Continuous.subtype_mk ?_ h_unitary
    simp only [hφ]
    fun_prop
  · -- The coefficient at `B x`, with `x` the highest vector, is that of `x` for the Gram form: a
    -- product of principal minors of `k` in the decreasing order `p` of `u ()`, as is `dsCoeff` on
    -- this group.
    obtain ⟨p, hp⟩ := exists_equiv_decreasingPosition (hu ()).1
    set x : WeylIndex 𝔰.κ w → ℂ := highestVector w u with hx
    calc _ = star (B.val *ᵥ x) ⬝ᵥ φ (schur w fun _ : Unit ↦ k.val.val) *ᵥ B.val *ᵥ x :=
          dotProduct_comm _ _
      _ = x ⬝ᵥ weylGramOver *ᵥ (schur w fun _ : Unit ↦ k.val.val) *ᵥ x := by
          simp [hx, hφ, h_gram, star_mulVec, star_highestVector, dotProduct_mulVec, mul_assoc,
            star_eq_conjTranspose]
      _ = (u ()).dsCoeff k := by
          simpa [hx, weylRep, hp, highestVector, funext (hu.lowestKType_eq _),
            dsCoeff_of_mem_maxCompactU (hu.hasGap () 0) (k := ⟨k, _⟩) k.prop] using!
            weylRep_coeff_eq_prod_weightMinors (κ := w) (e := 0) (fun _ : Unit ↦ p) _

/-- If every positive root difference `(l i - l j) / 2` (for `l j < l i`) is at most `M ≥ 1`, then
Weyl's dimension polynomial at `l` is at most `M ^ (card n).choose 2 / ∏ i < card n, i!`. -/
lemma weylDimensionPoly_le {n : Type} [Fintype n]
    {l : n → ℤ} {M : ℝ} (hM : 1 ≤ M)
    (h_diff : ∀ i j : n, l j < l i → (l i - l j : ℝ) / 2 ≤ M) :
    weylDimensionPoly l ≤ M ^ (Fintype.card n).choose 2 /
      ∏ i ∈ Finset.range (Fintype.card n), (i.factorial : ℝ) := by
  classical
  let S : Finset (n × n) := univ.filter fun p : n × n ↦ l p.2 < l p.1
  have h_prod : ∏ i : n, ∏ j : n with l j < l i, (l i - l j : ℝ) / 2 =
      ∏ p ∈ S, (l p.1 - l p.2 : ℝ) / 2 := by
    simp only [S, Finset.prod_filter]
    exact (Fintype.prod_prod_type' _).symm
  have h_card : S.card ≤ (Fintype.card n).choose 2 := by
    have h_disj : Disjoint S (S.map (Equiv.prodComm n n).toEmbedding) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_map] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
        Equiv.prodComm_apply, Prod.swap] at hp hq
      omega
    have h_sub : S ∪ S.map (Equiv.prodComm n n).toEmbedding ⊆ (univ : Finset n).offDiag := by
      intro p hp
      rw [Finset.mem_union, Finset.mem_map] at hp
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      rcases hp with hp | ⟨q, hq, rfl⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rintro h; rw [h] at hp; exact lt_irrefl _ hp
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap]
        rintro h; rw [h] at hq; exact lt_irrefl _ hq
    have h_two : 2 * S.card ≤ Fintype.card n * (Fintype.card n - 1) := by
      calc 2 * S.card = S.card + (S.map (Equiv.prodComm n n).toEmbedding).card := by
            rw [Finset.card_map, two_mul]
        _ = (S ∪ S.map (Equiv.prodComm n n).toEmbedding).card :=
            (Finset.card_union_of_disjoint h_disj).symm
        _ ≤ (univ : Finset n).offDiag.card := Finset.card_le_card h_sub
        _ = Fintype.card n * Fintype.card n - Fintype.card n := by
            rw [Finset.offDiag_card, Finset.card_univ]
        _ = Fintype.card n * (Fintype.card n - 1) := by rw [Nat.mul_sub_one]
    rw [Nat.choose_two_right]
    omega
  have h_num : ∏ p ∈ S, (l p.1 - l p.2 : ℝ) / 2 ≤ M ^ (Fintype.card n).choose 2 := by
    calc ∏ p ∈ S, (l p.1 - l p.2 : ℝ) / 2
        ≤ ∏ _ ∈ S, M := Finset.prod_le_prod₀
          (fun p hp ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have : (l p.2 : ℝ) < (l p.1 : ℝ) := Int.cast_lt.2 hp
            linarith)
          (fun p hp ↦ h_diff p.1 p.2 (Finset.mem_filter.1 hp).2)
      _ = M ^ S.card := Finset.prod_const M
      _ ≤ M ^ (Fintype.card n).choose 2 := pow_le_pow_right₀ hM h_card
  rw [weylDimensionPoly, h_prod]
  exact div_le_div_of_nonneg_right h_num (Finset.prod_nonneg fun i _ ↦ by positivity)

/-- Exact formula for the quotient of the volumes of `U(k)` and `U(r)` for `k ≤ r`:
`volU k / volU r = (∏_{k ≤ i < r} i!) / (2 ^ (r - k) * π ^ (∑_{k ≤ i < r} (i + 1)))`. -/
lemma volU_div_volU_eq {k r : ℕ} (hkr : k ≤ r) :
    volU k / volU r =
      (∏ i ∈ Ico k r, (i.factorial : ℝ)) /
        (2 ^ (r - k) * Real.pi ^ (∑ i ∈ Ico k r, (i + 1))) := by
  calc volU k / volU r = ∏ i ∈ Ico k r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 r, ← prod_range_mul_prod_Ico _ hkr, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ = ∏ i ∈ Ico k r, (i.factorial : ℝ) / (2 * Real.pi ^ (i + 1)) :=
        prod_congr rfl fun i _ ↦ by simp [sphereDensity, div_eq_mul_inv]
    _ = (∏ i ∈ Ico k r, (i.factorial : ℝ)) /
          (2 ^ (r - k) * Real.pi ^ (∑ i ∈ Ico k r, (i + 1))) := by
        rw [prod_div_distrib, prod_mul_distrib, prod_const, Nat.card_Ico, prod_pow_eq_pow_sum]

/-- Exact formula for `𝔰.scaledVolumeRatio`: the factor `π ^ ((2 ϱ + 1) k)` cancels identically
against the denominator of `volU k / volU r`, leaving
`(∏_{k ≤ i < r} i!) / (2 ^ (2 ϱ + 1) * π ^ ((ϱ + 1) * (2 ϱ + 1)))`. -/
lemma scaledVolumeRatio_eq (𝔰 : Shape) :
    𝔰.scaledVolumeRatio =
      (∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ)) /
        (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1))) := by
  have h_r : 𝔰.r = 𝔰.k + (2 * 𝔰.ϱ + 1) := by
    change Fintype.card 𝔰.BesselIndex = Fintype.card 𝔰.κ + (2 * 𝔰.ϱ + 1)
    simp +arith
  have hkr : 𝔰.k ≤ 𝔰.r := by omega
  have h_sub : 𝔰.r - 𝔰.k = 2 * 𝔰.ϱ + 1 := by omega
  have h_sum : ∑ i ∈ Ico 𝔰.k 𝔰.r, (i + 1) =
      (2 * 𝔰.ϱ + 1) * 𝔰.k + (𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, h_sub]
    have h_tri : ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (x + 1) = (𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, Nat.add_sub_cancel]
      have h_div : (2 * 𝔰.ϱ + 1) * (2 * 𝔰.ϱ) / 2 = (2 * 𝔰.ϱ + 1) * 𝔰.ϱ := by
        rw [← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ two_pos]
      rw [h_div]
      ring
    calc ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (𝔰.k + x + 1)
        = ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (𝔰.k + (x + 1)) := by
          refine Finset.sum_congr rfl fun x _ ↦ by omega
      _ = (2 * 𝔰.ϱ + 1) * 𝔰.k + ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (x + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (2 * 𝔰.ϱ + 1) * 𝔰.k + (𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1) := by rw [h_tri]
  rw [Shape.scaledVolumeRatio, volU_div_volU_eq hkr, h_sub, h_sum, pow_add]
  have h_pi : Real.pi ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp [h_pi]
  ring

/-- Generic Weyl dimension × scaled volume ratio bound for ANY shape `𝔰` and ANY discrete-series
parameter `param : 𝔰.BesselIndex → ℤ` bounded by `L₀ ≥ 1` (zero `Data P` or `D.paramW` dependence;
`actual-bessel-fit.md` §4). The upper superfactorial `∏_{k ≤ i < r} i!` cancels identically between
`weylDimensionPoly` and `scaledVolumeRatio`. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le {𝔰 : Shape}
    {param : 𝔰.BesselIndex → ℤ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (h_abs : ∀ i : 𝔰.BesselIndex, |param i| ≤ (L₀ : ℤ)) :
    weylDimensionPoly param * 𝔰.scaledVolumeRatio ≤
      (L₀ : ℝ) ^ (𝔰.r.choose 2) /
        (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
          ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) := by
  have hM : (1 : ℝ) ≤ (L₀ : ℝ) := mod_cast hL₀
  have h_diff : ∀ i j : 𝔰.BesselIndex, param j < param i →
      (param i - param j : ℝ) / 2 ≤ (L₀ : ℝ) := fun i j _ ↦ by
    have hi := h_abs i
    have hj := h_abs j
    rify at hi hj
    have h1 := (abs_le.1 hi).2
    have h2 := (abs_le.1 hj).1
    linarith
  have h_weyl : weylDimensionPoly param ≤
      (L₀ : ℝ) ^ (𝔰.r.choose 2) / ∏ i ∈ Finset.range 𝔰.r, (i.factorial : ℝ) :=
    weylDimensionPoly_le hM h_diff
  have h_nonneg : 0 ≤ 𝔰.scaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  have hkr : 𝔰.k ≤ 𝔰.r := by
    change Fintype.card 𝔰.κ ≤ Fintype.card 𝔰.BesselIndex
    simp +arith
  have h_ico_ne : (∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 i.factorial_ne_zero
  calc weylDimensionPoly param * 𝔰.scaledVolumeRatio
      ≤ ((L₀ : ℝ) ^ (𝔰.r.choose 2) /
          ∏ i ∈ Finset.range 𝔰.r, (i.factorial : ℝ)) * 𝔰.scaledVolumeRatio :=
        mul_le_mul_of_nonneg_right h_weyl h_nonneg
    _ = ((L₀ : ℝ) ^ (𝔰.r.choose 2) /
          ((∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) *
            ∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ))) *
          ((∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ)) /
            (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)))) := by
        rw [Finset.prod_range_mul_prod_Ico _ hkr, scaledVolumeRatio_eq]
    _ = (L₀ : ℝ) ^ (𝔰.r.choose 2) /
          (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
            ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) := by
        field_simp [h_ico_ne]

/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If a
Bessel function `F` is fixed by convolution with `deg * c_l`, then each coordinate of `F` is fixed
by right convolution with the kernel `l.dsKernel`, carried over from `USign ε` by the frame. -/
lemma integral_dsKernel_mul_eq_of_convolve_eq {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] [IsHermitianInvolution 𝔰.J₁] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (hF_fix : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (y : 𝔰.G₁) (j : I) :
    ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  calc ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j :=
        (eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j).symm
    _ = F y j := by rw [hF_fix]

end Colmez.RankLocal
