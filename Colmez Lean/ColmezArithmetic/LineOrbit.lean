import ColmezArithmetic.FieldPower

/-!
# The prime orbit in the local induction formula

Each prime of the Galois overfield occurs once per element of its
decomposition group. Dividing by inertia leaves the absolute residue
degree. No unramified assumption is used.
-/
noncomputable section
open Finset MulAction NumberField SharedLean.Artin SharedLean.CM IsDedekindDomain
open scoped Classical Pointwise
namespace Colmez

theorem sum_inv_smul {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (x : X) (S : Finset X) (hs : (S : Set X) = orbit G x) (f : X → ℂ) :
    ∑ g : G, f (g⁻¹ • x) = (Nat.card (stabilizer G x) : ℂ) * ∑ y ∈ S, f y := by
  let := (show (orbit G x).Finite from hs ▸ S.finite_toSet).fintype
  have hS : ∑ y ∈ S, f y = ∑ y : orbit G x, f y.val :=
    sum_subtype _ (fun y => show y ∈ (S : Set X) ↔ _ by rw [hs]) _
  rw [hS, Nat.card_eq_fintype_card]
  calc
    _ = ∑ g : G, f (g • x) := Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
    _ = ∑ y : orbit G x × stabilizer G x, f y.1.val :=
      Fintype.sum_equiv (orbitProdStabilizerEquivGroup G x).symm _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, mul_sum]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}
local notation "A" => (K ≃ₐ[ℚ] K)

theorem PrimeLift.orbit_sum (v : PrimeLift K p) (hp : p.Prime) (f : Ideal (𝓞 K) → ℂ) :
    (Fintype.card (v.ideal.inertia A) : ℂ)⁻¹ * ∑ x : A, f (x⁻¹ • v.ideal) =
      ∑ W ∈ primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K), (W.inertiaDeg ℤ : ℂ) * f W := by
  have := v.over
  have := v.prime
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hn
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  let S := primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hs : (S : Set (Ideal (𝓞 K))) = orbit A v.ideal := by
    rw [Algebra.IsInvariant.orbit_eq_primesOver ℤ _ _ (Ideal.span {(p : ℤ)})]
    exact coe_primesOverFinset hn _
  have hu : (Nat.card (v.ideal.inertia A) : ℂ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α := v.ideal.inertia A)).ne'
  rw [sum_inv_smul v.ideal S hs f, Ideal.card_stabilizer_eq_card_inertia_mul_finrank
    (Ideal.span {(p : ℤ)}), Nat.cast_mul, ← Nat.card_eq_fintype_card, mul_assoc,
    inv_mul_cancel_left₀ hu, mul_sum]
  refine sum_congr rfl fun W hW => ?_
  have ho : W ∈ orbit A v.ideal := hs ▸ (show W ∈ (S : Set (Ideal (𝓞 K))) from hW)
  obtain ⟨x, rfl⟩ := ho
  rw [Ideal.inertiaDeg_smul]

theorem induced_coeff_primes (H : Subgroup A) {χ : H → ℂ} (hχ : IsClass χ)
    (hp : p.Prime) (n : ℕ) :
    (arithmeticData K).coeff (H.indClassFun χ) p n =
      (Nat.card H : ℂ)⁻¹ * ∑ W ∈ primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (W.inertiaDeg ℤ : ℂ) * residueTrace W (p ^ n) H χ := by
  rw [induced_coeff H hχ hp, mul_left_comm]
  exact congrArg ((Nat.card H : ℂ)⁻¹ * ·)
    ((arithmeticLift K hp).orbit_sum hp (fun W => residueTrace W (p ^ n) H χ))

end Colmez
