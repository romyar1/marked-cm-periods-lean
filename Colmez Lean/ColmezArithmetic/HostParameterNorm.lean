/-
Adapted from Axiom Math, New/Reduction/OneSidedBound.lean, lines 336–458,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Reduction.Data.FieldsAndPlaces

/-!
# The norm obstruction for the auxiliary CM host

The chosen residue class is an involution modulo the conductor. Its
powers avoid minus one in both parities of the degree of the base.
-/

noncomputable section
open DirichletCharacter Filter Finset Real ZMod
namespace Colmez.HostParameter

set_option maxHeartbeats 1700000

/-- For every totally real number field `k`, `q₀ > 0` with `16 ∣ q₀`, and totally positive
`δ : 𝓞 k` with `q₀ ∣ δ - (q₀ / 2 - 1)`, both conjuncts of `Parameters.q₀_dvd_and_not_dvd` hold:
`(q₀ : 𝓞 k) ∣ 2 * (δ + 1)` and `¬q₀ ∣ (Ideal.span {δ}).absNorm + 1` (regardless of the parity of
`[k : ℚ]`). -/
lemma q₀_dvd_and_not_dvd_of_cong {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {q₀ : ℕ} (hq₀_pos : 0 < q₀) (hq₀_16 : 16 ∣ q₀)
    {δ : NumberField.RingOfIntegers k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hδ_cong : (q₀ : NumberField.RingOfIntegers k) ∣
      δ - ((q₀ / 2 - 1 : ℕ) : NumberField.RingOfIntegers k)) :
    (q₀ : NumberField.RingOfIntegers k) ∣ 2 * (δ + 1) ∧ ¬q₀ ∣ (Ideal.span {δ}).absNorm + 1 := by
  obtain ⟨r, rfl⟩ := hq₀_16
  have hr_pos : 0 < r := by omega
  obtain ⟨t, ht⟩ := hδ_cong
  have hδ_eq : δ = ((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) +
      ((16 * r : ℕ) : NumberField.RingOfIntegers k) * t := by linear_combination ht
  constructor
  · refine ⟨1 + 2 * t, ?_⟩
    have h2 : (2 : NumberField.RingOfIntegers k) *
        (((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) + 1) =
        ((16 * r : ℕ) : NumberField.RingOfIntegers k) := by
      exact_mod_cast (show 2 * (16 * r / 2 - 1 + 1) = 16 * r by omega)
    calc (2 : NumberField.RingOfIntegers k) * (δ + 1)
        = 2 * (((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) + 1) +
            ((16 * r : ℕ) : NumberField.RingOfIntegers k) * (2 * t) := by rw [hδ_eq]; ring
      _ = ((16 * r : ℕ) : NumberField.RingOfIntegers k) * (1 + 2 * t) := by rw [h2]; ring
  · have h_norm_pos : 0 < Algebra.norm ℤ δ := by
      have h_real (ψ : k →+* ℂ) : ψ (δ : k) = ((ψ (δ : k)).re : ℂ) := by
        have h_im : (ψ (δ : k)).im = 0 := by
          have hreal_pl := NumberField.IsTotallyReal.isReal (NumberField.InfinitePlace.mk ψ)
          have hreal_emb := NumberField.ComplexEmbedding.isReal_iff.1
            (NumberField.InfinitePlace.isReal_iff.1 hreal_pl)
          have hconj := RingHom.congr_fun hreal_emb (δ : k)
          have hmk := NumberField.InfinitePlace.embedding_mk_eq ψ
          rcases hmk with heq | heq
          · rw [heq] at hconj
            have := congrArg Complex.im hconj
            simp [NumberField.ComplexEmbedding.conjugate] at this
            linarith
          · rw [heq] at hconj
            have := congrArg Complex.im hconj
            simp [NumberField.ComplexEmbedding.conjugate] at this
            linarith
        exact Complex.ext rfl (by simpa using h_im)
      have h_prod : ((Algebra.norm ℚ (δ : k) : ℚ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, ((σ (δ : k)).re : ℂ) := by
        have h0 := Algebra.norm_eq_prod_embeddings ℚ ℂ (δ : k)
        change algebraMap ℚ ℂ (Algebra.norm ℚ (δ : k)) = _
        rw [h0]
        exact Finset.prod_congr rfl fun σ _ ↦ h_real σ.toRingHom
      have h_norm_re : (Algebra.norm ℚ (δ : k) : ℝ) = ∏ σ : k →ₐ[ℚ] ℂ, (σ (δ : k)).re := by
        rw [← Complex.ofReal_prod] at h_prod
        have h1 := congrArg Complex.re h_prod
        rwa [Complex.ofReal_re, Complex.ratCast_re] at h1
      have h_pos_rat : (0 : ℝ) < (Algebra.norm ℚ (δ : k) : ℝ) := by
        rw [h_norm_re]
        exact Finset.prod_pos fun σ _ ↦ hδ_pos σ.toRingHom
      have h_pos_int : (0 : ℝ) < (Algebra.norm ℤ δ : ℝ) := by
        rwa [← Rat.cast_intCast, Algebra.coe_norm_int]
      exact_mod_cast h_pos_int
    have h_abs_eq : ((Ideal.span {δ}).absNorm : ℤ) = Algebra.norm ℤ δ := by
      rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg h_norm_pos.le]
    let b := NumberField.RingOfIntegers.basis k
    let f : ℤ →+* ZMod (16 * r) := Int.castRingHom (ZMod (16 * r))
    let c : ZMod (16 * r) := ((16 * r / 2 - 1 : ℕ) : ZMod (16 * r))
    have h_mat : (Algebra.leftMulMatrix b δ).map f = c • (1 : Matrix _ _ (ZMod (16 * r))) := by
      ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hδ_eq, add_mul, mul_assoc, map_add,
        Finsupp.coe_add, Pi.add_apply, map_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have h_first : (b.repr (((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) * b j)) i =
          ((16 * r / 2 - 1 : ℕ) : ℤ) * (b.repr (b j)) i := by
        have : ((16 * r / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) * b j =
            ((16 * r / 2 - 1 : ℕ) : ℤ) • b j := by simp [zsmul_eq_mul]
        rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h_second : (b.repr (((16 * r : ℕ) : NumberField.RingOfIntegers k) * (t * b j))) i =
          ((16 * r : ℕ) : ℤ) * (b.repr (t * b j)) i := by
        have : ((16 * r : ℕ) : NumberField.RingOfIntegers k) * (t * b j) =
            ((16 * r : ℕ) : ℤ) • (t * b j) := by simp [zsmul_eq_mul]
        rw [this, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hfq : f ((16 * r : ℕ) : ℤ) = 0 := by
        change (((16 * r : ℕ) : ℤ) : ZMod (16 * r)) = 0
        rw [Int.cast_natCast, ZMod.natCast_self]
      rw [h_first, h_second, map_mul, map_mul, hfq, zero_mul, add_zero, b.repr_self,
        Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp [f, c]
      · simp [hij, Ne.symm hij]
    have h_card : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers k)) =
        Module.finrank ℚ k := by
      rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
    have h_norm_mod : ((Ideal.span {δ}).absNorm : ZMod (16 * r)) = c ^ Module.finrank ℚ k := by
      have h1 := congrArg Matrix.det h_mat
      rw [Matrix.det_smul, Matrix.det_one, mul_one, h_card] at h1
      have h_det : ((Algebra.leftMulMatrix b δ).map f).det = f (Algebra.norm ℤ δ) := by
        rw [Algebra.norm_eq_matrix_det b]
        exact (f.map_det (Algebra.leftMulMatrix b δ)).symm
      rw [h_det, ← h_abs_eq] at h1
      simpa [f] using h1
    have hc_sq : c ^ 2 = 1 := by
      have h_eq_nat : (16 * r / 2 - 1) ^ 2 = 16 * r * (4 * r - 1) + 1 := by
        have h1 : 16 * r / 2 = 8 * r := by omega
        rw [h1]
        zify [show 1 ≤ 8 * r by omega, show 1 ≤ 4 * r by omega]
        ring
      have h_cast := congrArg (fun n : ℕ ↦ (n : ZMod (16 * r))) h_eq_nat
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_one] at h_cast
      exact h_cast
    intro hdvd
    have h_zero : (((Ideal.span {δ}).absNorm + 1 : ℕ) : ZMod (16 * r)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_add, Nat.cast_one, h_norm_mod] at h_zero
    rcases Nat.even_or_odd (Module.finrank ℚ k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, pow_mul, hc_sq, one_pow] at h_zero
      have h2_zero : ((2 : ℕ) : ZMod (16 * r)) = 0 := by
        rwa [show ((2 : ℕ) : ZMod (16 * r)) = 1 + 1 by norm_num]
      have h2_dvd : 16 * r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (16 * r)).1 h2_zero
      exact absurd (Nat.le_of_dvd (by omega) h2_dvd) (by omega)
    · rw [hm, pow_succ, pow_mul, hc_sq, one_pow, one_mul] at h_zero
      have h_sum : c + 1 = ((8 * r : ℕ) : ZMod (16 * r)) := by
        have h1 : (16 * r / 2 - 1 : ℕ) + 1 = 8 * r := by omega
        simpa [c] using congrArg (fun n : ℕ ↦ (n : ZMod (16 * r))) h1
      rw [h_sum] at h_zero
      have h8_dvd : 16 * r ∣ 8 * r := (ZMod.natCast_eq_zero_iff (8 * r) (16 * r)).1 h_zero
      exact absurd (Nat.le_of_dvd (by omega) h8_dvd) (by omega)

end Colmez.HostParameter
