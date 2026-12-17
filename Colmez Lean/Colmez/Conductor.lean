import Colmez.Inertia
import SharedLean.CM.Ramification

/-!
# The local conductor of a marked type

The group acts on a Dedekind domain and on the labels of the type.
The sum over lifts in the splitting group is evaluated one lower
ramification group at a time. The cutoff is computed from the action.
-/
noncomputable section
open Finset SharedLean.CM
open scoped Classical
namespace Colmez
variable {G R X : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]
    [MulAction G X]

/-- Artin's local conductor with the factor `1 / |I₀|`. -/
def localArtin (G : Type*) [Group G] [Fintype G] [MulSemiringAction G R]
    (P : Ideal R) : Functional G where
  toFun u := (Fintype.card (P.inertia G) : ℂ)⁻¹ *
    ∑ j ∈ range (ramificationCutoff G P), ∑ g : lowerGroup G P j, (u 1 - u g.val)
  map_add' u v := by
    simp only [Pi.add_apply, add_sub_add_comm, sum_add_distrib, mul_add]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub, ← mul_sum, mul_left_comm]

@[simp] theorem localArtin_one (P : Ideal R) : localArtin G P 1 = 0 := by
  simp [localArtin]

/-- The automorphisms carrying the marked label out of a transported type. -/
def exits (S : Set X) (τ : X) (s : G) : Finset G :=
  univ.filter fun g => (s * g * s⁻¹) • τ ∉ S

theorem one_notMem_exits {S : Set X} {τ : X} (ht : τ ∈ S) (s : G) :
    1 ∉ exits S τ s := by simp [exits, ht]

variable [IsDedekindDomain R] [FaithfulSMul G R] {P : Ideal R}

theorem sum_exit_orders (hp : Prime P) (S : Set X) {τ : X} (ht : τ ∈ S) (s : G) :
    (∑ g ∈ exits S τ s, (multiplicity P (conjugateDifference g R) : ℂ)) =
      ∑ j ∈ range (ramificationCutoff G P), ∑ g : lowerGroup G P j,
        (1 - markedRaw S τ (s * g.val * s⁻¹)) := by
  rw [← Nat.cast_sum, sum_breaks hp _ (one_notMem_exits ht s)]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, exits, mem_filter,
    mem_univ, true_and, markedRaw, ind]
  refine sum_congr rfl fun j _ => sum_congr rfl fun g _ => ?_
  split <;> simp_all

/-- Equation before the last averaging over rational primes in §2.1.
No tame hypothesis or chosen uniformizer is needed. -/
theorem marked_conductor (hp : Prime P) (S : Set X) {τ : X} (ht : τ ∈ S) :
    localArtin G P (marked S τ) =
      (Fintype.card (P.inertia G) : ℂ)⁻¹ *
        ((Fintype.card G : ℂ)⁻¹ * ∑ s : G, ∑ g ∈ exits S τ s,
          (multiplicity P (conjugateDifference g R) : ℂ)) := by
  simp_rw [sum_exit_orders hp S ht]
  change _ * (∑ j ∈ range (ramificationCutoff G P), ∑ g : lowerGroup G P j,
    (marked S τ (1 : G) - marked S τ g.val)) = _
  congr 1
  rw [sum_comm (s := univ), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := univ), mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [marked_one S ht, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    mul_sub, inv_mul_cancel₀ (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  rfl

end Colmez
