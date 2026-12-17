import Colmez.Conductor
import SharedLean.CM.DifferentSum
import SharedLean.CM.TraceAxis

/-!
# The finite correction in the component formula

We sum over the prime ideals of the Galois field with the logarithmic
absolute-norm weight divided by the degree. For a Galois orbit over p
the sum of these weights multiplied by the order of inertia is log p.
The formulas below keep all the individual primes in the sum.
-/
noncomputable section
open Finset SharedLean.CM NumberField Module
open scoped Classical Real
namespace Colmez
variable (K : Type*) [Field K] [NumberField K]

/-- We use this sum on corrections supported on primes of the different. -/
def differentSum (f : Ideal (𝓞 K) → ℂ) : ℂ :=
  ∑ P ∈ differentSupport K, f P * (Real.log (P.absNorm : ℝ) : ℂ) / finrank ℚ K

theorem differentSum_sub (f g : Ideal (𝓞 K) → ℂ) :
    differentSum K (fun P => f P - g P) = differentSum K f - differentSum K g := by
  simp only [differentSum, sub_mul, sub_div, sum_sub_distrib]

theorem differentSum_order :
    differentSum K (fun P => multiplicity P (differentIdeal ℤ (𝓞 K))) =
      (Real.log (rootDiscr K) : ℂ) := by
  rw [log_rootDiscr_by_places, differentSum]
  push_cast
  rfl

/-- The logarithmic Artin conductor as a linear functional, averaging over
the prime ideals above each rational prime. -/
def conductor : Functional (K ≃ₐ[ℚ] K) :=
  ∑ P ∈ differentSupport K,
    ((Fintype.card (P.inertia (K ≃ₐ[ℚ] K)) : ℂ) *
      Real.log (P.absNorm : ℝ) / finrank ℚ K) • localArtin (K ≃ₐ[ℚ] K) P

theorem conductor_apply (u : (K ≃ₐ[ℚ] K) → ℂ) :
    conductor K u = differentSum K (fun P =>
      (Fintype.card (P.inertia (K ≃ₐ[ℚ] K)) : ℂ) * localArtin (K ≃ₐ[ℚ] K) P u) := by
  simp only [conductor, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, differentSum]
  refine sum_congr rfl fun P _ => ?_
  ring

@[simp] theorem conductor_one : conductor K 1 = 0 := by
  simp [conductor_apply, differentSum]

variable {K}

/-- Finite correction for one Hodge quotient. The argument M records the
orders of the projected ideals for all transported marks. -/
def quotientCorrection (M : Ideal (𝓞 K) → (K ≃ₐ[ℚ] K) → ℕ) : ℂ :=
  differentSum K (fun P => (multiplicity P (differentIdeal ℤ (𝓞 K)) : ℂ) -
    (Fintype.card (K ≃ₐ[ℚ] K) : ℂ)⁻¹ * ∑ s, (M P s : ℂ))

theorem quotientCorrection_eq (M : Ideal (𝓞 K) → (K ≃ₐ[ℚ] K) → ℕ)
    (u : (K ≃ₐ[ℚ] K) → ℂ)
    (h : ∀ P ∈ differentSupport K, localArtin (K ≃ₐ[ℚ] K) P u =
      (Fintype.card (P.inertia (K ≃ₐ[ℚ] K)) : ℂ)⁻¹ *
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℂ)⁻¹ * ∑ s, (M P s : ℂ))) :
    quotientCorrection M = (Real.log (rootDiscr K) : ℂ) - conductor K u := by
  rw [quotientCorrection, differentSum_sub, differentSum_order, conductor_apply]
  apply congrArg (fun z : ℂ => (Real.log (rootDiscr K) : ℂ) - z)
  unfold differentSum
  refine sum_congr rfl fun P hP => ?_
  dsimp only
  rw [h P hP, mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

/-- A version for an arbitrary label set. Each lift is counted separately,
so no transitivity assumption on the label action is needed. -/
theorem quotientCorrection_lifts {X : Type*} [MulAction (K ≃ₐ[ℚ] K) X]
    (S : Set X) {τ : X} (ht : τ ∈ S) :
    quotientCorrection (K := K) (fun P s =>
      ∑ g ∈ exits S τ s, multiplicity P (conjugateDifference g (𝓞 K))) =
      (Real.log (rootDiscr K) : ℂ) - conductor K (marked S τ) := by
  let _ := integer_aut_faithful K
  apply quotientCorrection_eq
  intro P hP
  simp only [Nat.cast_sum]
  exact marked_conductor (prime_of_mem_differentSupport hP) S ht

/-- Add the two Colmez period identities and the degree of the tensor of
the two quotient lines. The two scalar finite contributions Cw, Cz can
include primes away from the different. They cancel in the comparison. -/
theorem component_of_degree (P : Functional (K ≃ₐ[ℚ] K)) (a : (K ≃ₐ[ℚ] K) → ℂ)
    (H : ℝ) (arch Cw Cz Qw Qz : ℂ)
    (hperiod : 2 * P a = arch - (Cw + Cz + Real.log (rootDiscr K)))
    (hdegree : 2 * (H : ℂ) = -arch + Real.log (2 * π) + (Qw + Qz))
    (hw : Qw - Cw = (Real.log (rootDiscr K) : ℂ) - conductor K a)
    (hz : Qz - Cz = (Real.log (rootDiscr K) : ℂ) - conductor K a) :
    ComponentIdentity P (conductor K) a H (rootDiscr K) := by
  unfold ComponentIdentity
  linear_combination hdegree + hperiod + hw + hz

end Colmez
