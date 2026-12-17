import Colmez.MatrixCongruence
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Primitive directions and the scalar factor in §8

The first nonintegral coefficient in a primitive direction can occur only
when the two exponents are a power of the residue characteristic and 1, in
either order. For a factor in that direction the two additivity comparisons
imply integrality after the substitution `T ↦ pT`. These are one-variable
consequences of the cube argument preceding the matrix congruences.
-/

noncomputable section

open PowerSeries Finset IsLocalRing
open Colmez.MatrixCongruence

namespace Colmez.MatrixFactors

variable {K : Type*} [CommRing K] {O : Subring K}

/-- Multiplication by a unit of the integral ring reflects integrality. -/
theorem mem_of_unit_mul {u : O} (hu : IsUnit u) {a : K} (ha : (u : K) * a ∈ O) :
    a ∈ O := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hv' : (v : K) * (u : K) = 1 := congrArg O.subtype hv
  simpa only [← mul_assoc, hv', one_mul] using O.mul_mem v.property ha

section Classification

variable {p : ℕ} [hp : Fact p.Prime] [IsLocalRing O] [CharP (ResidueField O) p]

/-- The mixed terms in the additivity comparison imply the prime-power
restriction on the total degree in either of the two sets of variables. -/
theorem power_of_mixed_terms {d : ℕ} (hd : 0 < d) {a : K} (ha : a ∉ O)
    (hm : ∀ k, 0 < k → k < d → (d.choose k : K) * a ∈ O) :
    ∃ e, d = p ^ e := by
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hd ?_⟩
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  rw [Nat.modEq_zero_iff_dvd]
  by_contra h
  have hu : IsUnit (d.choose k : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
    exact h
  apply ha
  exact mem_of_unit_mul hu (by simpa using hm k hk1 (by omega))

/-- Both middle-binomial tests together with coprimality of the primitive
direction leave only a Frobenius power against a linear variable. -/
theorem primitive_direction {r s n : ℕ} (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (hc : Nat.Coprime r s) {a : K} (ha : a ∉ O)
    (h₁ : ∀ k, 0 < k → k < r * n → ((r * n).choose k : K) * a ∈ O)
    (h₂ : ∀ k, 0 < k → k < s * n → ((s * n).choose k : K) * a ∈ O) :
    ∃ h, (r = p ^ h ∧ s = 1) ∨ (s = p ^ h ∧ r = 1) := by
  obtain ⟨e, he⟩ := power_of_mixed_terms (p := p) (Nat.mul_pos hr hn) ha h₁
  obtain ⟨f, hf⟩ := power_of_mixed_terms (p := p) (Nat.mul_pos hs hn) ha h₂
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show r ∣ p ^ e by rw [← he]; exact dvd_mul_right _ _)
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show s ∣ p ^ f by rw [← hf]; exact dvd_mul_right _ _)
  by_cases h : u = 0
  · exact ⟨v, .inr ⟨hv, by simp [hu, h]⟩⟩
  by_cases h' : v = 0
  · exact ⟨u, .inl ⟨hu, by simp [hv, h']⟩⟩
  have hrp : p ∣ r := hu.symm ▸ dvd_pow_self p h
  have hsp : p ∣ s := hv.symm ▸ dvd_pow_self p h'
  exact (hp.out.ne_one (Nat.eq_one_of_dvd_coprimes hc hrp hsp)).elim

end Classification

/-- All coefficients of the series lie in the integral subring. -/
def integralSeries (O : Subring K) : Subring (PowerSeries K) :=
  (PowerSeries.map O.subtype).range

lemma mem_integralSeries_iff {F : PowerSeries K} :
    F ∈ integralSeries O ↔ ∀ n, coeff n F ∈ O := by
  constructor
  · rintro ⟨G, rfl⟩ n
    rw [coeff_map]
    exact (coeff n G).property
  · intro h
    refine ⟨mk (fun n ↦ ⟨_, h n⟩), ?_⟩
    ext n
    rw [coeff_map, coeff_mk]
    rfl

/-- Additivity modulo integral factors, oriented to take differences. -/
def Additive (O : Subring K) (F : PowerSeries K) : Prop :=
  ∀ x y : O, Compared (integralSeries O)
    (rescale (x : K) F * rescale (y : K) F) (rescale ((x : K) + y) F)

/-- The other variable supplies the opposite comparison after raising the
scalars to the exponent `r`. -/
def PowerAdditive (O : Subring K) (F : PowerSeries K) (r : ℕ) : Prop :=
  ∀ x y : O, Compared (integralSeries O) (rescale (((x : K) + y) ^ r) F)
    (rescale ((x : K) ^ r) F * rescale ((y : K) ^ r) F)

variable {F : PowerSeries K}

/-- Subtracting arguments requires cancellation of a *normalized* series,
not division by an arbitrary integral factor. -/
theorem integral_difference (h0 : coeff 0 F = 1) (ha : Additive O F)
    {x y : O} (h : Compared (integralSeries O) (rescale (x : K) F) (rescale (y : K) F)) :
    rescale ((x : K) - y) F ∈ integralSeries O := by
  have he : ((↑(x - y) : K) + y) = x := sub_add_cancel _ _
  have had := ha (x - y) y
  rw [he] at had
  obtain ⟨u, hu, heq⟩ := had.trans h
  have hunit : IsUnit (rescale (y : K) F) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_rescale, h0]
    simp
  exact (hunit.mul_left_inj.mp heq).symm ▸ hu

/-- If a factor has a nonintegral coefficient, any pair of scalars compared
by adjunction must coincide on the residue field. -/
theorem residue_eq_of_comparison [IsLocalRing O] (h0 : coeff 0 F = 1)
    (ha : Additive O F) (hn : ∃ n, coeff n F ∉ O) {x y : O}
    (h : Compared (integralSeries O) (rescale (x : K) F) (rescale (y : K) F)) :
    residue O x = residue O y := by
  by_contra hne
  have hu : IsUnit (x - y) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
    exact hne
  obtain ⟨n, hn⟩ := hn
  have hcoeff := mem_integralSeries_iff.mp (integral_difference h0 ha h) n
  rw [coeff_rescale] at hcoeff
  apply hn
  exact mem_of_unit_mul (hu.pow n) (by simpa using hcoeff)

/-- Repeating the two scalar comparisons `m` times gives the comparison of
the arguments `m^r` and `m` without any denominators. -/
theorem compare_power (ha : Additive O F) {r : ℕ} (hr : 0 < r)
    (hp : PowerAdditive O F r) (m : ℕ) :
    Compared (integralSeries O) (rescale ((m : K) ^ r) F) (rescale (m : K) F) := by
  induction m with
  | zero => exact ⟨1, (integralSeries O).one_mem, by simp [zero_pow hr.ne']⟩
  | succ m ih =>
    have hself : Compared (integralSeries O) (rescale ((1 : K) ^ r) F) (rescale (1 : K) F) :=
      ⟨1, (integralSeries O).one_mem, by simp⟩
    have h₁ := hp m 1
    have h₂ := ha m 1
    simp only [SubringClass.coe_natCast, Subring.coe_one] at h₁ h₂
    rw [Nat.cast_succ]
    exact h₁.trans ((ih.mul hself).trans h₂)

/-- Integrality of `F(pT)` for a genuine exit. We divide the difference
`p^r - p` only by the unit `p^(r-1)-1`. -/
theorem scaled_integral [IsLocalRing O] {p r : ℕ} [CharP (ResidueField O) p]
    (h0 : coeff 0 F = 1) (ha : Additive O F) (hr : 1 < r)
    (hp : PowerAdditive O F r) (n : ℕ) : coeff n F * (p : K) ^ n ∈ O := by
  have hc : Compared (integralSeries O)
      (rescale (↑((p : O) ^ r) : K) F) (rescale (↑(p : O) : K) F) := by
    simpa using compare_power ha (by omega : 0 < r) hp p
  have hi := mem_integralSeries_iff.mp (integral_difference h0 ha hc) n
  rw [coeff_rescale] at hi
  have hu : IsUnit ((p : O) ^ (r - 1) - 1) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, map_one, map_pow, map_natCast,
      CharP.cast_eq_zero _ p, zero_pow (by omega), zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  apply mem_of_unit_mul (hu.pow n)
  have he : ((p : K) ^ (r - 1) - 1) * p = (p : K) ^ r - p := by
    rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (by omega), one_mul]
  have hsub (x y : O) : (↑(x - y) : K) = (x : K) - y := rfl
  simp only [Subring.coe_pow, hsub, SubringClass.coe_natCast, Subring.coe_one] at hi ⊢
  rw [mul_comm (coeff n F), ← mul_assoc, ← mul_pow, he]
  exact hi

section Exits

variable {p h : ℕ} [IsLocalRing O]
variable {A E : Type*}

/-- The residual form of adjunction identifies the actual target. Here `ρ`
evaluates integral elements in the different embeddings. Injectivity of the
residue maps is the unramifiedness input. Complex conjugation `c` takes each
mark outside the type, so a genuine obstruction cannot have exponent zero. -/
theorem exit_of_adjunction (ρ : E → A → O) (g c : E → E) (Φ : Set E)
    (hinj : Function.Injective (fun i ↦ fun v ↦ residue O (ρ i v)))
    (hfrob : ∀ i v, residue O (ρ (g i) v) = residue O (ρ i v) ^ p)
    (hc : ∀ i ∈ Φ, c i ∉ Φ)
    {i j : E} (hi : i ∈ Φ) (hj : j ∈ Φ)
    (h0 : coeff 0 F = 1) (ha : Additive O F) (hn : ∃ n, coeff n F ∉ O)
    (hadj : ∀ v, Compared (integralSeries O)
      (rescale ((ρ i v : K) ^ p ^ h) F) (rescale (ρ (c j) v : K) F)) :
    0 < h ∧ (g^[h]) i = c j ∧ (g^[h]) i ∉ Φ := by
  have hit : (g^[h]) i = c j := by
    apply hinj
    funext v
    have it (n : ℕ) : residue O (ρ ((g^[n]) i) v) = residue O (ρ i v) ^ p ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hfrob, ih, pow_succ p n, pow_mul]
    change residue O (ρ ((g^[h]) i) v) = residue O (ρ (c j) v)
    rw [it, ← map_pow]
    apply residue_eq_of_comparison h0 ha hn
    simpa only [Subring.coe_pow] using hadj v
  have hex : (g^[h]) i ∉ Φ := hit.symm ▸ hc j hj
  refine ⟨?_, hit, hex⟩
  by_contra! hzero
  have : h = 0 := by omega
  subst h
  exact hex hi

/-- Build the precise factor used by `matrix_congruence` once the scalar
comparisons and the independent-variable additivity comparison are known.
No separate scaled-integrality assumption is required. -/
def exitFactor [CharP (ResidueField O) p] {σ : Type*} [Finite σ] {H : ℕ} [hp : Fact p.Prime]
    (hh : 0 < h) (h0 : coeff 0 F = 1) (ha : Additive O F)
    (hpw : PowerAdditive O F (p ^ h))
    (hjet : ∀ x ∈ integralJets σ O H, x ∈ nilradical (Jet σ K H) →
             ∀ y ∈ integralJets σ O H, y ∈ nilradical (Jet σ K H) →
      let a := fun n ↦ jet (σ := σ) H (MvPowerSeries.C (coeff n F))
      Compared (integralJets σ O H) (evaluate H a x * evaluate H a y) (evaluate H a (x + y))) :
    Factor σ O H p where
  series := F
  normalized := h0
  scaled n _ := scaled_integral h0 ha (one_lt_pow₀ hp.out.one_lt hh.ne') hpw n
  additive := hjet

end Exits

end Colmez.MatrixFactors
