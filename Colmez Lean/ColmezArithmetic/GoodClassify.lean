import ColmezArithmetic.GoodDegree

/-!
# Classifying a primitive direction from its two scalar comparisons

The two arguments may be interchanged first. With the larger degree
on the left, coprimality forces degree one on the right. The direction
can then be read directly from its power comparisons.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MatrixFactors PowerSeries

variable {K : Type} [CommRing K] {O : Subring K} {F G : PowerSeries K}

theorem reverse_normalized (hf : coeff 0 F = 1) (hg : coeff 0 G = 1)
    (he : Compared (integralSeries O) F G) : Compared (integralSeries O) G F := by
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := he
  simp only [coeff_zero_eq_constantCoeff] at hf hg
  have h0 : constantCoeff u = 1 := by
    rw [map_mul,hg,mul_one,← coeff_zero_eq_constantCoeff,coeff_map,
      coeff_zero_eq_constantCoeff] at hf
    exact Subtype.ext hf
  refine ⟨_,⟨invOfUnit u 1,rfl⟩,?_⟩
  rw [← mul_assoc, ← map_mul, invOfUnit_mul u 1 h0, map_one, one_mul]

theorem additive_of_degree_one (h₀ : coeff 0 F = 1) (ha : PowerAdditive O F 1) :
    MatrixFactors.Additive O F := by
  intro x y
  have h := ha x y
  simp only [pow_one] at h
  apply reverse_normalized _ _ h
  · simp [h₀]
  · rw [coeff_zero_eq_constantCoeff,map_mul,← coeff_zero_eq_constantCoeff]
    simp [h₀]

variable {p : ℕ} [hp : Fact p.Prime] {r s : ℕ}

theorem oriented_direction {F : PowerSeries ℂ_[p]}
    (hs : 0 < s) (hrs : s ≤ r) (hc : Nat.Coprime r s)
    (h₀ : coeff 0 F = 1) (hn : ∃ n, coeff n F ∉ valRingCp p)
    (hr : PowerAdditive (valRingCp p) F r) (hs' : PowerAdditive (valRingCp p) F s) :
    ∃ h, r = p ^ h ∧ s = 1 := by
  classical
  let n := Nat.find hn
  have hn' : coeff n F ∉ valRingCp p := Nat.find_spec hn
  have hpos : 0 < n := Nat.pos_of_ne_zero fun he => hn' (by rw [he,h₀]; exact one_mem _)
  have hl : Below (valRingCp p) F n := fun k hk => by
    by_contra h; exact (Nat.find_min hn hk) h
  obtain ⟨a,ha⟩ := factor_degree (hs.trans_le hrs) h₀ hpos hr hl hn'
  obtain ⟨b,hb⟩ := factor_degree hs h₀ hpos hs' hl hn'
  have hba : b ≤ a := by
    have he : p ^ b ≤ p ^ a := by rw [← hb, ← ha]; exact Nat.mul_le_mul_right _ hrs
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp he
  have hd : s ∣ r := by
    obtain ⟨t,ht⟩ := pow_dvd_pow p hba
    refine ⟨t,Nat.eq_of_mul_eq_mul_right hpos ?_⟩
    rw [ha,ht,← hb,mul_right_comm]
  have hs1 : s = 1 := Nat.eq_one_of_dvd_coprimes hc hd (dvd_refl _)
  obtain ⟨h,_,he⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show r ∣ p ^ a by rw [← ha]; exact dvd_mul_right _ _)
  exact ⟨h,he,hs1⟩

end Colmez.Local.Good
