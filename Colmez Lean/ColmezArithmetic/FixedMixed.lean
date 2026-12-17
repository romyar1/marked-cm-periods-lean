import ColmezArithmetic.FixedWeights

/-!
# The mixed-block lemma at fixed primes

Rather than extract the primitive rays one by one, group them by the
sign of the difference of the two block degrees. The strict pieces
are controlled by the p-scaling identity. The part of equal degrees
is controlled by adjunction and addition of a scalar difference.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries

variable {σ K : Type} [DecidableEq σ] [NormedField K] [IsUltrametricDist K]
    {F G : MvPowerSeries σ K} (r s : σ → ℕ) {a b u t : K}

omit [IsUltrametricDist K] in
theorem balanced_scale (hF : F.constantCoeff = 1) (z : K) :
    scale r z (balanced (gap r s) F) = scale s z (balanced (gap r s) F) := by
  ext d
  rw [coeff_scale, coeff_scale]
  by_cases h : gap r s d = 0
  · rw [gap_apply, sub_eq_zero, Int.ofNat_inj] at h
    rw [h]
  · rw [balanced_support _ hF h, mul_zero, mul_zero]

omit [DecidableEq σ] [IsUltrametricDist K] in
theorem Equivalent.remove (h : Equivalent (F * G) F) (hF : F.constantCoeff = 1) : Integral G := by
  obtain ⟨U, _, hu, he⟩ := h
  have hf : IsUnit F := isUnit_iff_constantCoeff.mpr (by rw [hF]; exact isUnit_one)
  rw [mul_comm U] at he
  exact (hf.mul_left_cancel he).symm ▸ hu

/-- The equal-degree piece of a mixed factor is integral after
rescaling the first block by a − b. -/
theorem balanced_integral (hF : F.constantCoeff = 1)
    (hadj : Equivalent (scale r a F) (scale s b F))
    (hadd : Equivalent (scale r a F) (scale r b F * scale r (a - b) F)) :
    Integral (scale r (a - b) (balanced (gap r s) F)) := by
  have h := (hadd.symm.trans hadj).balance (gap r s) (by simp [hF])
  rw [balanced_mul _ (by simp [hF]) (by simp [hF])] at h
  simp only [scale, balanced_rescale _ hF] at h
  rw [← show scale r b (balanced (gap r s) F) =
    rescale (fun i => b ^ s i) (balanced (gap r s) F) from balanced_scale r s hF b] at h
  exact h.remove (by simp [hF])

/-- The same radius works in all directions in a block. No
coprimality assumption on their bidegrees is needed. -/
theorem mixed_integral (hF : F.constantCoeff = 1) (hu₀ : 0 < ‖u‖) (hu : ‖u‖ < 1)
    (htu : ‖t‖ ≤ ‖u‖) (htd : ‖t‖ ≤ ‖a - b‖)
    (hp : Equivalent (scale r u F) (scale s u F))
    (hadj : Equivalent (scale r a F) (scale s b F))
    (hadd : Equivalent (scale r a F) (scale r b F * scale r (a - b) F)) :
    Integral (scale r t F) := by
  have hpos := (positive_integral r s hF hu₀ hu hp).smaller r htu
  have hneg := (negative_integral r s hF hu₀ hu hp).smaller r htu
  have hmid := (balanced_integral r s hF hadj hadd).smaller r htd
  rw [balanced, map_mul, map_mul] at hmid
  have hc := (hmid.mul (hneg.inv (by simp))).mul (hpos.inv (by simp))
  rw [mul_assoc _ (scale r t (cancelPositive (-gap r s) F)), MvPowerSeries.mul_inv_cancel _ (by simp), mul_one,
    mul_assoc, MvPowerSeries.mul_inv_cancel _ (by simp), mul_one] at hc
  exact hc

end Colmez.Local.Fixed
