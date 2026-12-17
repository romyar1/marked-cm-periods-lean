import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A simultaneous generator modulo all powers of one prime

Let P be a nonzero maximal ideal of a Dedekind domain with finite
residue field of order q. Lift a generator of the residue units,
perturbing its lift a so that a^q - a has order one. The powers
of this element generate the successive quotients of the P-adic
filtration, so the same a works at every precision.
-/
noncomputable section
open Polynomial Finset
namespace SharedLean.CM

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Ideal R}

theorem uniformizer_layer (hp : P.IsMaximal) (hn : P ≠ ⊥)
    {t : R} (ht : t ∈ P) (ht' : t ∉ P ^ 2) (n : ℕ) :
    Ideal.span {t ^ n} ⊔ P ^ (n + 1) = P ^ n := by
  obtain ⟨I, hi⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr ht)
  have hc : I ^ n ⊔ P = ⊤ := by
    by_contra h
    have he := hp.eq_of_le h (show P ≤ I ^ n ⊔ P from le_sup_right)
    have hd : P ∣ I ^ n := Ideal.dvd_iff_le.mpr (he.symm ▸ le_sup_left)
    have hle := Ideal.dvd_iff_le.mp ((Ideal.prime_of_isPrime hn hp.isPrime).dvd_of_dvd_pow hd)
    exact ht' ((Ideal.span_singleton_le_iff_mem _).mp (by
      rw [hi, sq]; exact Ideal.mul_mono le_rfl hle))
  rw [← Ideal.span_singleton_pow, hi, mul_pow, pow_succ, ← Ideal.mul_sup, hc, Ideal.mul_top]

omit [IsDedekindDomain R] in
theorem residue_power_difference [P.IsMaximal] [Fintype (R ⧸ P)] {x y : R}
    (h : x - y ∈ P) :
    x ^ Fintype.card (R ⧸ P) - y ^ Fintype.card (R ⧸ P) ∈ P ^ 2 := by
  let _ := Ideal.Quotient.field P
  rw [sq, ← geom_sum₂_mul]
  refine Ideal.mul_mem_mul ?_ h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  simp only [map_mul, map_pow, Ideal.Quotient.eq.mpr h, geom_sum₂_self,
    FiniteField.cast_card_eq_zero, zero_mul]

theorem exists_primitive_lift [hp : P.IsMaximal] [Fintype (R ⧸ P)] (hn : P ≠ ⊥)
    (u : R ⧸ P) :
    ∃ a : R, Ideal.Quotient.mk P a = u ∧ a ^ Fintype.card (R ⧸ P) - a ∉ P ^ 2 := by
  let q := Fintype.card (R ⧸ P)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u
  by_cases he : a ^ q - a ∈ P ^ 2
  · have ht : ∃ t ∈ P, t ∉ P ^ 2 := by
      by_contra! h
      exact (P.pow_lt_self hn hp.ne_top 2 le_rfl).not_ge fun x hx => h x hx
    obtain ⟨t, ht, ht'⟩ := ht
    have hd : a + t - a ∈ P := by simpa using ht
    refine ⟨a + t, (Ideal.Quotient.eq.mpr hd).trans ha, fun hf => ht' ?_⟩
    have h := (P ^ 2).sub_mem ((P ^ 2).add_mem (residue_power_difference hd) he) hf
    convert h using 1
    change t = ((a + t) ^ q - a ^ q + (a ^ q - a)) - ((a + t) ^ q - (a + t))
    ring
  · exact ⟨a, ha, he⟩

/-- A single integral polynomial generator at all precisions, with
no ramification restriction or hypothesis on the global class group. -/
theorem exists_local_generator [hp : P.IsMaximal] [Finite (R ⧸ P)] (hn : P ≠ ⊥) :
    ∃ a : R, ∀ (n : ℕ) (x : R), ∃ f : ℤ[X], x - aeval a f ∈ P ^ n := by
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (R ⧸ P)
  let q := Fintype.card (R ⧸ P)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (R ⧸ P)ˣ)
  obtain ⟨a, ha, hπ⟩ := exists_primitive_lift hn (u : R ⧸ P)
  have hres (x : R) : ∃ f : ℤ[X], x - aeval a f ∈ P := by
    rw [show (fun f : ℤ[X] => x - aeval a f ∈ P) =
      (fun f => Ideal.Quotient.mk P x = Ideal.Quotient.mk P (aeval a f)) from
      funext fun _ => propext Ideal.Quotient.eq.symm]
    by_cases hx : Ideal.Quotient.mk P x = 0
    · exact ⟨0, by rw [map_zero, map_zero, hx]⟩
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 _ hx)))
    refine ⟨X ^ m, ?_⟩
    rw [map_pow, aeval_X, map_pow, ha]
    exact congrArg Units.val hm.symm
  have hπ₀ : a ^ q - a ∈ P := by
    rw [← Ideal.Quotient.eq, map_pow]
    exact FiniteField.pow_card _
  refine ⟨a, ?_⟩
  intro n x
  induction n with
  | zero => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    rw [← uniformizer_layer hp hn hπ₀ hπ n] at hf
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hf
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨g, hg⟩ := hres b
    refine ⟨f + (X ^ q - X) ^ n * g, ?_⟩
    rw [map_add, map_mul, map_pow, map_sub, map_pow, aeval_X, ← sub_sub, ← he, pow_succ]
    have hs := Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ₀ n) hg
    rw [pow_succ] at hz
    convert (P ^ n * P).add_mem hs hz using 1
    ring

end SharedLean.CM
