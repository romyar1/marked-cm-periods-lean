import ColmezArithmetic.Restriction
import Colmez.FiniteComparison

/-!
# Ramification and the Hodge projection in a Galois splitting field

The smaller field can be nonnormal. All primes and ideal orders below
are taken upstairs. An equality of ideals gives the valuation sum over
the fiber of the restriction map, including the wild terms.
-/
noncomputable section
open Finset New.Colmez SharedLean.CM NumberField
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)
local notation "τ𝓞" => (integralLabel (E := E) (K := K))

theorem lift_projection_le (τ : X) (s : Finset X) :
    eigenIdeal τ𝓞 τ s ≤ eigenIdeal (integerFamily K) 1 (univ.filter fun g : G => g • τ ∈ s) := by
  rintro _ ⟨v, hv, rfl, hz⟩
  refine ⟨fun g => v (g • τ), ?_, rfl, fun g hg => hz _ (mem_filter.mp hg).2⟩
  clear hz
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact conjVec_mem_typeLattice (integerFamily K) (integralLabel τ a)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul b _ _ h => exact Submodule.smul_mem _ b h

variable [IsGalois ℚ K]

theorem fiber_projection (hm : FullProduct (integerFamily K) 1) (τ : X) (s : Finset X)
    (hs : τ ∉ s) :
    eigenIdeal τ𝓞 τ s = eigenIdeal (integerFamily K) 1 (univ.filter fun g : G => g • τ ∈ s) := by
  let _ := integer_aut_faithful K
  refine le_antisymm (lift_projection_le τ s) ?_
  rw [subset_projection _ actionFamily_injective _ hm _ (by simp [hs])]
  simp only [actionFamily_difference]
  rw [← prod_fiberwise_eq_prod_filter univ s (fun g : G => g • τ)]
  refine le_trans (le_of_eq ?_) (prod_diffIdeal_le_eigenIdeal τ𝓞 τ s)
  refine prod_congr rfl fun ρ hρ => ?_
  rw [diffIdeal_comm, difference_over_fiber hm τ ρ (fun h => hs (h ▸ hρ))]

theorem fiber_order {P : Ideal (𝓞 K)} (hp : Prime P) (hm : FullProduct (integerFamily K) 1)
    (τ ρ : X) (hne : ρ ≠ τ) :
    multiplicity P (diffIdeal (integralLabel ρ) (integralLabel τ)) =
      ∑ g ∈ (P.inertia G : Set G).toFinset with g • τ = ρ,
        multiplicity P (conjugateDifference g (𝓞 K)) := by
  let _ := integer_aut_faithful K
  rw [difference_over_fiber hm τ ρ hne]
  have h1 {g : G} (hg : g • τ = ρ) : g ≠ 1 := fun he => hne (hg.symm.trans (by simp [he]))
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [Finset.emultiplicity_prod hp, Nat.cast_sum]
  refine Eq.trans ?_ (sum_subset (filter_subset_filter _ (subset_univ _)) ?_).symm
  · exact sum_congr rfl fun g hg => (FiniteMultiplicity.of_prime_left hp
      (conjugateDifference_ne_bot (h1 (mem_filter.mp hg).2) (𝓞 K))).emultiplicity_eq_multiplicity
  · intro g hg h
    have hn : g ∉ P.inertia G := fun h' => h (mem_filter.mpr
      ⟨Set.mem_toFinset.mpr h', (mem_filter.mp hg).2⟩)
    have hv : ¬0 < multiplicity P (conjugateDifference g (𝓞 K)) := by
      rw [← lowerGroup_iff_lt hp (h1 (mem_filter.mp hg).2), lowerGroup_zero]
      exact hn
    rw [Nat.eq_zero_of_not_pos hv, Nat.cast_zero]


/-- The projected Hodge ideal with the prime transported by s, written
using a fixed prime and a transported marked type. -/
def hodgeProjection (S : Set X) (τ : X) (s : G) : Ideal (𝓞 K) :=
  eigenIdeal τ𝓞 (s⁻¹ • τ) (univ.filter fun ρ => s • ρ ∉ S)

theorem hodgeProjection_eq (hm : FullProduct (integerFamily K) 1)
    {S : Set X} {τ : X} (ht : τ ∈ S) (s : G) :
    hodgeProjection S τ s = eigenIdeal (integerFamily K) 1 (exits S τ s) := by
  rw [hodgeProjection, fiber_projection hm _ _ (by simp [ht])]
  congr 1
  ext g
  simp [exits, mul_smul]

theorem hodgeProjection_conductor (hm : FullProduct (integerFamily K) 1)
    {S : Set X} {τ : X} (ht : τ ∈ S) {P : Ideal (𝓞 K)} (hp : Prime P) :
    localArtin G P (marked S τ) = (Fintype.card (P.inertia G) : ℂ)⁻¹ *
      ((Fintype.card G : ℂ)⁻¹ * ∑ s : G, (multiplicity P (hodgeProjection S τ s) : ℂ)) := by
  let _ := integer_aut_faithful K
  rw [marked_conductor hp S ht]
  simp_rw [hodgeProjection_eq hm ht, projection_order hp hm _ (one_notMem_exits ht _),
    Nat.cast_sum]

end Colmez
