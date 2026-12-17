import ColmezArithmetic.GoodResidue

/-!
# First nonintegral terms of a multiplicative comparison

Below the first nonintegral degree, all mixed contributions in
a convolution lie in the valuation ring. The n-th coefficient of
a product is therefore the sum of the two leading contributions
modulo the integral ring.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MatrixFactors PowerSeries Finset

variable {K : Type} [CommRing K] {O : Subring K} {F G H : PowerSeries K} {n : ℕ}

def Below (O : Subring K) (F : PowerSeries K) (n : ℕ) : Prop :=
  ∀ k < n, coeff k F ∈ O

theorem Below.mul (hf : Below O F n) (hg : Below O G n) : Below O (F * G) n := by
  intro k hk
  rw [coeff_mul]
  apply O.sum_mem
  rintro ⟨i,j⟩ he
  have hh : i + j = k := mem_antidiagonal.mp he
  exact O.mul_mem (hf i (by omega)) (hg j (by omega))

theorem Below.rescale {a : K} (hf : Below O F n) (ha : a ∈ O) :
    Below O (PowerSeries.rescale a F) n := by
  intro k hk
  rw [coeff_rescale]
  exact O.mul_mem (O.pow_mem ha _) (hf k hk)

theorem Below.product_error (hf : Below O F n) (hg : Below O G n) (hn : 0 < n)
    (hF : coeff 0 F = 1) (hG : coeff 0 G = 1) :
    coeff n (F * G) - (coeff n F + coeff n G) ∈ O := by
  have h : coeff n ((F - 1) * (G - 1)) ∈ O := by
    rw [coeff_mul]
    apply O.sum_mem
    rintro ⟨i,j⟩ he
    have hh : i + j = n := mem_antidiagonal.mp he
    rw [map_sub,map_sub]
    by_cases hi : i = 0
    · subst i; simp [hF]
    by_cases hj : j = 0
    · subst j; simp [hG]
    simpa [coeff_one,hi,hj] using O.mul_mem (hf i (by omega)) (hg j (by omega))
  rw [sub_mul,mul_sub,one_mul,mul_one,map_sub,map_sub,map_sub] at h
  simpa [coeff_one,hn.ne',sub_add_eq_sub_sub] using h

theorem compared_error (hg : Below O G n) (hh : Below O H n) (hn : 0 < n)
    (hF : coeff 0 F = 1) (hG : coeff 0 G = 1) (hH : coeff 0 H = 1)
    (he : Compared (integralSeries O) F (G * H)) :
    coeff n F - (coeff n G + coeff n H) ∈ O := by
  obtain ⟨U,hu,rfl⟩ := he
  have hU := mem_integralSeries_iff.mp hu
  have hu' : Below O U n := fun i _ => hU i
  have hgh : coeff 0 (G * H) = 1 := by
    simp only [coeff_zero_eq_constantCoeff] at hG hH ⊢
    rw [map_mul,hG,hH,one_mul]
  have h0 : coeff 0 U = 1 := by
    simp only [coeff_zero_eq_constantCoeff] at hF hgh ⊢
    rwa [map_mul,hgh,mul_one] at hF
  have he₁ := hu'.product_error (hg.mul hh) hn h0 hgh
  have he₂ := hg.product_error hh hn hG hH
  convert O.add_mem (O.add_mem he₁ (hU n)) he₂ using 1
  ring

end Colmez.Local.Good
