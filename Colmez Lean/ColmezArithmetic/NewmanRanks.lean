import ColmezArithmetic.NewmanConductor

/-!
# Conductors from the dimensions of fixed spaces

The local exponent is the ramification-weighted sum of codimensions.
This identifies the conductor functional used by the period criterion
with the representation-theoretic logarithmic conductor.
-/

noncomputable section
open Finset NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez
variable {G R V : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Complex codimension of the subspace of H-invariants. -/
def fixedCodim (ρ : Representation ℂ G V) (H : Subgroup G) : ℕ :=
  finrank ℂ V - finrank ℂ (Representation.invariants (ρ.comp H.subtype))

theorem character_sum_fixedCodim (ρ : Representation ℂ G V) (H : Subgroup G) :
    (∑ h : H, (ρ.character 1 - ρ.character h.val)) =
      (Fintype.card H : ℂ) * fixedCodim ρ H := by
  have he : (Fintype.card H : ℂ)⁻¹ * (∑ h : H, ρ.character h.val) =
      finrank ℂ (Representation.invariants (ρ.comp H.subtype)) := by
    simpa [inertiaMean] using inertiaMean_eq_trace ρ H (g := 1) (Subgroup.one_mem _) 0
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Representation.char_one, fixedCodim,
    Nat.cast_sub (Submodule.finrank_le _), ← he, mul_sub, mul_inv_cancel_left₀ hn]

/-- The rational local Artin exponent. Its integrality is not needed
for the logarithmic comparison. -/
def artinExponent (ρ : Representation ℂ G V) (P : Ideal R) : ℚ :=
  ∑ j ∈ range (ramificationCutoff G P),
    (Fintype.card (lowerGroup G P j) : ℚ) / Fintype.card (P.inertia G) *
      fixedCodim ρ (lowerGroup G P j)

theorem localArtin_character (ρ : Representation ℂ G V) (P : Ideal R) :
    localArtin G P ρ.character = (artinExponent ρ P : ℂ) := by
  simp only [localArtin, LinearMap.coe_mk, AddHom.coe_mk,
    artinExponent, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [character_sum_fixedCodim]
  ring

omit [FiniteDimensional ℂ V] in
theorem artinExponent_nonneg (ρ : Representation ℂ G V) (P : Ideal R) :
    0 ≤ artinExponent ρ P :=
  sum_nonneg fun _ _ => mul_nonneg (div_nonneg (by positivity) (by positivity)) (by positivity)

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- The ordinary logarithmic conductor computed at one prime above each p. -/
def artinLogConductor (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) : ℝ :=
  ∑ p ∈ conductorPrimes K, if hp : p.Prime then
    Real.log p * artinExponent ρ (arithmeticLift K hp).ideal else 0

omit [FiniteDimensional ℂ V] in
theorem artinLogConductor_nonneg (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) :
    0 ≤ artinLogConductor ρ := by
  refine sum_nonneg fun p hp => ?_
  have h := prime_of_mem_conductorPrimes hp
  rw [dite_eq_left h]
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.one_le))
    (Rat.cast_nonneg.mpr (artinExponent_nonneg _ _))

theorem conductor_character (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) :
    conductor K ρ.character = (artinLogConductor ρ : ℂ) := by
  rw [conductor_eq_rationalConductor (u := ρ.character) (fun s g => ρ.char_conj g s),
    rationalConductor, LinearMap.sum_apply, artinLogConductor, Complex.ofReal_sum]
  refine sum_congr rfl fun p hp => ?_
  have h := prime_of_mem_conductorPrimes hp
  rw [dite_eq_left h, dite_eq_left h, LinearMap.smul_apply, smul_eq_mul, localArtin_character,
    Complex.ofReal_mul, Complex.ofReal_ratCast]

/-- The analytic hypotheses expressed with Frobenius traces and
codimensions of the fixed spaces of every lower ramification group. -/
def ArithmeticArtinInputs (c : Conjugation (K ≃ₐ[ℚ] K)) (Z : ℂ → Functional (K ≃ₐ[ℚ] K)) :
    Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ (K ≃ₐ[ℚ] K) (Fin n → ℂ)),
    ρ.IsIrreducible → ρ c.val = -1 → ∃ (L M : ℂ → ℂ) (ε : ℂ),
      ArtinContinuation (arithmeticData_normalizes K) Z ρ L ∧ ε ≠ 0 ∧
        CompletedEquation n (artinLogConductor ρ) ε L M ∧ Z 0 (dual ρ.character) = logDeriv M 0

theorem ArithmeticArtinInputs.toOddArtinInputs {c : Conjugation (K ≃ₐ[ℚ] K)}
    {Z : ℂ → Functional (K ≃ₐ[ℚ] K)} (h : ArithmeticArtinInputs c Z) :
    OddArtinInputs c (arithmeticData_normalizes K) Z (conductor K) := by
  intro n ρ hi ho
  rw [conductor_character]
  exact h n ρ hi ho

end Colmez
