import ColmezArithmetic.RelativeAxis
import ColmezArithmetic.NewmanQuadraticNorm

/-!
# The finite part of the component comparison for arbitrary CM fields

Compute the normalized degree of the full axis using transitivity, and
subtract the average of the projected Hodge ideals. The result only
involves the root discriminant of the smaller field and the Artin
conductor on its splitting group.
-/
noncomputable section
open Finset NumberField SharedLean.CM New.Colmez
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)
local notation "τ𝓞" => (integralLabel (E := E) (K := K))

def axisDegree (τ : X) : ℂ :=
  differentSum K (fun P => multiplicity P (eigenIdeal τ𝓞 τ (univ.erase τ)))

def projectionDegree (S : Set X) (τ : X) : ℂ :=
  differentSum K (fun P => (Fintype.card G : ℂ)⁻¹ *
    ∑ s : G, (multiplicity P (hodgeProjection S τ s) : ℂ))

variable [IsGalois ℚ K]

theorem axisDegree_eq (τ : X) :
    axisDegree τ = (Real.log (rootDiscr E) : ℂ) := by
  let _ := τ.toAlgebra
  have h : axisDegree τ = differentSum K (fun P =>
      (multiplicity P (differentIdeal ℤ (𝓞 K)) : ℂ) -
      (multiplicity P (differentIdeal (𝓞 E) (𝓞 K)) : ℂ)) := by
    unfold axisDegree differentSum
    refine sum_congr rfl fun P hP => ?_
    dsimp only
    rw [full_label_axis]
    have hp := prime_of_mem_differentSupport hP
    have ht := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E) (𝓞 K)
    have he : multiplicity P (differentIdeal ℤ (𝓞 K)) =
        multiplicity P (differentIdeal (𝓞 E) (𝓞 K)) +
        multiplicity P (Ideal.map (integralLabel τ) (differentIdeal ℤ (𝓞 E))) := by
      rw [ht]
      apply multiplicity_mul hp
      rw [← ht]
      exact FiniteMultiplicity.of_prime_left hp differentIdeal_ne_bot
    rw [he, Nat.cast_add, add_sub_cancel_left]
  rw [h, differentSum_sub, differentSum_order, differentSum_relative,
    Real.log_div (SharedLean.CM.rootDiscr_pos K).ne' (SharedLean.CM.rootDiscr_pos E).ne',
    Complex.ofReal_sub, sub_sub_cancel]

theorem projectionDegree_eq {S : Set X} {τ : X} (ht : τ ∈ S) :
    projectionDegree S τ = conductor K (marked S τ) := by
  rw [projectionDegree, conductor_apply]
  unfold differentSum
  refine sum_congr rfl fun P hP => ?_
  dsimp only
  rw [hodgeProjection_conductor (integer_full_product K) ht (prime_of_mem_differentSupport hP),
    mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

/-- The finite change of metric from the full de Rham lattice to the
quotient line, including the primes of wild ramification. -/
theorem label_correction {S : Set X} {τ : X} (ht : τ ∈ S) :
    axisDegree τ - projectionDegree S τ =
      (Real.log (rootDiscr E) : ℂ) - conductor K (marked S τ) := by
  rw [axisDegree_eq, projectionDegree_eq ht]

/-- The inertia-fiber statement of the ramification lemma in terms of
orders of difference ideals. -/
theorem inertia_fiber_order {P : Ideal (𝓞 K)} (hp : Prime P) (τ ρ : X) (hne : ρ ≠ τ) :
    multiplicity P (diffIdeal (integralLabel ρ) (integralLabel τ)) =
      ∑ g ∈ (P.inertia G : Set G).toFinset with g • τ = ρ,
        multiplicity P (conjugateDifference g (𝓞 K)) :=
  fiber_order hp (integer_full_product K) τ ρ hne

end Colmez
