import Colmez.Conductor
import ColmezArithmetic.Projection

/-! Identify the ramification sum with an actual coordinate ideal in
the Galois case. The family consists of every element of the acting group,
with the marked coordinate at the identity. -/
noncomputable section
open Finset SharedLean.CM New.Colmez
open scoped Classical
namespace Colmez
variable {G R : Type*} [Group G] [Fintype G] [CommRing R] [IsDedekindDomain R]
    [MulSemiringAction G R] [FaithfulSMul G R]

omit [Fintype G] [IsDedekindDomain R] in
theorem actionFamily_injective :
    Function.Injective (MulSemiringAction.toRingHom G R) := by
  intro g h he
  exact FaithfulSMul.eq_of_smul_eq_smul (α := R) (RingHom.congr_fun he)

omit [Fintype G] [FaithfulSMul G R] [IsDedekindDomain R] in
theorem actionFamily_difference (g : G) :
    diffIdeal (MulSemiringAction.toRingHom G R 1) (MulSemiringAction.toRingHom G R g) =
      conjugateDifference g R := by
  rw [diffIdeal_comm, diffIdeal, conjugateDifference]
  change Ideal.span (Set.range fun a : R => g • a - (1 : G) • a) = _
  simp only [one_smul]

variable [DecidableEq G] {P : Ideal R}

theorem projection_order (hp : Prime P) (hm : FullProduct (MulSemiringAction.toRingHom G R) 1)
    (s : Finset G) (hs : 1 ∉ s) :
    multiplicity P (eigenIdeal (MulSemiringAction.toRingHom G R) 1 s) =
      ∑ g ∈ s, multiplicity P (conjugateDifference g R) := by
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [subset_projection _ actionFamily_injective 1 hm s hs, Finset.emultiplicity_prod hp, Nat.cast_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [actionFamily_difference]
  exact (FiniteMultiplicity.of_prime_left hp (conjugateDifference_ne_bot
    (show g ≠ 1 from fun h => hs (h ▸ hg)) R)).emultiplicity_eq_multiplicity

/-- Normalized average of the orders of the Hodge projection ideal.
The family of automorphisms indexes the coordinates of the full lattice. -/
theorem projection_conductor (hp : Prime P)
    (hm : FullProduct (MulSemiringAction.toRingHom G R) 1) (S : Set G) (ht : 1 ∈ S) :
    localArtin G P (marked S (1 : G)) =
      (Fintype.card (P.inertia G) : ℂ)⁻¹ *
        ((Fintype.card G : ℂ)⁻¹ * ∑ s : G,
          (multiplicity P (eigenIdeal (MulSemiringAction.toRingHom G R) 1
            (exits S (1 : G) s)) : ℂ)) := by
  rw [marked_conductor hp S ht]
  simp_rw [projection_order hp hm _ (one_notMem_exits ht _), Nat.cast_sum]

end Colmez
