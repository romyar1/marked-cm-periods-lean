import Lib.Adelic.AutomorphicForms.PAdicGauge

/-!
# Freeness at two distinct residue characteristics

An element reducing to one with order prime to the residue
characteristic is one. Its geometric sum reduces to an invertible
scalar matrix. Applied to any element of prime order in a rational
stabilizer, one of the two marked primes always gives this test.
-/

noncomputable section
open New New.Space NumberField Matrix IsLocalRing Finset
open scoped Classical Matrix
namespace Colmez.LiftSum

variable {n : Type} [Fintype n] [DecidableEq n]

theorem local_eq_one {R : Type} [CommRing R] [IsLocalRing R] (t : GL n R) {p : ℕ}
    (hp : (p : ResidueField R) ≠ 0) (ht : t ^ p = 1)
    (hr : GeneralLinearGroup.map (residue R) t = 1) : t = 1 := by
  have hmat : (residue R).mapMatrix t.val = 1 := congrArg Units.val hr
  have hpow : t.val ^ p = 1 := congrArg Units.val ht
  have hunit : IsUnit (∑ i ∈ range p, t.val ^ i) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, map_sum]
    simp only [map_pow, hmat, one_pow, sum_const, card_range, ← Nat.cast_smul_eq_nsmul
      (ResidueField R) p, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hp
  apply Units.ext
  change t.val = 1
  apply sub_eq_zero.mp
  apply hunit.mul_right_cancel
  rw [zero_mul, mul_geom_sum, hpow, sub_self]

private theorem gl_injective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (GeneralLinearGroup.map (n := n) f) := by
  intro a b h
  apply Units.ext
  ext i j
  exact hf (congrArg (fun u : GL n S => u.val i j) h)

variable {E : Type} [Field E] [CMType E] {w : FinPlace E}

theorem atPlace_eq_one (k : stdLevel E n) {p : ℕ} (hp : (p : ResField w) ≠ 0)
    (hk : k.val ^ p = 1) (hr : stdLevel.reduceAt w k = 1) : k.val.atPlace w = 1 := by
  obtain ⟨t, ht⟩ := mem_stdLevel_iff.mp k.property w
  change GL n (LocInt w) at t
  change GeneralLinearGroup.map (LocInt w).subtype t = k.val.atPlace w at ht
  have hr' := (stdLevel.reduceAt_eq_of_atPlace (k := k) ht.symm).symm.trans hr
  have hpow : t ^ p = 1 := by
    apply gl_injective (f := (LocInt w).subtype) Subtype.val_injective
    rw [map_pow, ht, ← map_pow, hk, map_one, map_one]
  rw [← ht, local_eq_one t hp hpow hr', map_one]

theorem rational_eq_one {y : Gf E n} (hy : y ∈ stdRatPoints) (hw : y.atPlace w = 1) : y = 1 := by
  obtain ⟨γ, rfl⟩ := hy
  have he : GeneralLinearGroup.map ((evalAt w).comp (algebraMap E (𝔸f E))) γ.val = 1 := by
    change GeneralLinearGroup.map (evalAt w) ((stdSpace E n).embFin γ).val = 1 at hw
    rw [stdSpace_embFin] at hw
    exact hw
  have hγ : γ = 1 := by
    apply Subtype.ext
    apply gl_injective ((evalAt w).comp (algebraMap E (𝔸f E))).injective
    exact he.trans (map_one _).symm
  rw [hγ, map_one]

/-- No lower bound on the residue field sizes is necessary. -/
theorem free_of_two_places {K : Subgroup (Gf E n)} [IsLevel K]
    (hred : ∀ p : ℕ, p.Prime → ∃ w : FinPlace E, (p : ResField w) ≠ 0 ∧
      ∀ y ∈ K, ∃ hy : y ∈ stdLevel E n, stdLevel.reduceAt w ⟨y,hy⟩ = 1)
    (g : Gf E n) : classAut stdRatPoints K g = ⊥ := by
  let H := classAut stdRatPoints K g
  let : Finite H := HasFiniteType.finite_aut g
  let : Fintype H := Fintype.ofFinite _
  rw [Subgroup.eq_bot_iff_card, Nat.card_eq_fintype_card]
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card p hd
  obtain ⟨w, hw, h⟩ := hred p hp
  obtain ⟨hk, hr⟩ := h (g⁻¹ * y.val * g) y.property.2
  have hy' : y.val ^ p = 1 := by rw [← hy]; exact congrArg Subtype.val (pow_orderOf_eq_one y)
  have hk' : (g⁻¹ * y.val * g) ^ p = 1 := by
    have h := map_pow (MulAut.conj g⁻¹) y.val p
    rw [hy', map_one] at h
    simpa only [MulAut.conj_apply, inv_inv] using h.symm
  have he := atPlace_eq_one ⟨_,hk⟩ hw hk' hr
  have h₁ : y = 1 := by
    apply Subtype.ext
    apply rational_eq_one (w := w) y.property.1
    simp only [map_mul, map_inv] at he
    rw [mul_assoc, inv_mul_eq_one] at he
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  rw [h₁, orderOf_one] at hy
  exact hp.ne_one hy.symm

end Colmez.LiftSum
