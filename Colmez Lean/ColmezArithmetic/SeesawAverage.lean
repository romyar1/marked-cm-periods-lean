import ColmezArithmetic.SeesawCombination
import Lib.Weil.DualPair.Defs

/-!
# The quotient away from the gluing prime

A section of an additive quotient need only be additive modulo integral
vectors. Reducing its cleared coordinates embeds the quotient into the
residue matrices. Its order therefore divides their cardinality. This
gives the denominator and all conjugate size bounds for a vacuum
projection expressed by an unnormalized sum over such a quotient.
-/

noncomputable section

open New New.Space NumberField Fintype

namespace Colmez.Seesaw

variable {E J Q : Type} [Field E] [CMType E] [Fintype J] [Fintype Q] [AddCommGroup Q]
    (𝔪 : Modulus E)

/-- Reduction after clearing a displacement detects exactly its
class modulo integral displacements. -/
theorem reduction_displacement (x y : 𝔸f E)
    (hx : 𝔪.generator.val * x ∈ Ô E) (hy : 𝔪.generator.val * y ∈ Ô E) :
    𝔪.reduction ⟨_, hx⟩ = 𝔪.reduction ⟨_, hy⟩ ↔ x - y ∈ Ô E := by
  rw [← sub_eq_zero, ← map_sub, 𝔪.reduction_eq_zero_iff_generator_inv_mul_mem,
    AddSubgroupClass.coe_sub]
  change 𝔪.generator⁻¹.val * (𝔪.generator.val * x - 𝔪.generator.val * y) ∈ Ô E ↔ _
  rw [← mul_sub, Units.inv_mul_cancel_left]

/-- The section can be nonlinear. The reduced map is additive because
all errors are integral. In the block with conjugate denominator one
uses the conjugates of the chosen representatives. -/
theorem quotient_card_dvd (z : Q → J → 𝔸f E)
    (hz : ∀ i j, 𝔪.generator.val * z i j ∈ Ô E)
    (ha : ∀ i k j, z (i+k) j - (z i j + z k j) ∈ Ô E)
    (hi : ∀ i k, (∀ j, z i j - z k j ∈ Ô E) → i = k) :
    card Q ∣ card 𝔪.ResidueRing ^ card J := by
  classical
  let f : Q → J → 𝔪.ResidueRing := fun i j ↦ 𝔪.reduction ⟨_, hz i j⟩
  have h : ∀ i k, f (i+k) = f i + f k := by
    intro i k
    funext j
    have hs : 𝔪.generator.val * (z i j + z k j) ∈ Ô E := by
      rw [mul_add]
      exact add_mem (hz i j) (hz k j)
    have he : (⟨_, hs⟩ : Ô E) = ⟨_, hz i j⟩ + ⟨_, hz k j⟩ := by
      apply Subtype.ext
      exact mul_add _ _ _
    have hh := (reduction_displacement 𝔪 _ _ (hz (i+k) j) hs).mpr (ha i k j)
    rw [he, map_add] at hh
    exact hh
  let F : Q →+ (J → 𝔪.ResidueRing) := AddMonoidHom.mk' f h
  have hinj : Function.Injective F := by
    intro i k hik
    exact hi i k fun j ↦ (reduction_displacement 𝔪 _ _ (hz i j) (hz k j)).mp (congrFun hik j)
  simpa only [Nat.card_eq_fintype_card, card_fun] using AddSubgroup.card_dvd_of_injective F hinj

variable {T D : Type*} [Fintype T] [AddCommGroup D] [Module ℂ D]

/-- Average only over the quotient away from the auxiliary prime. The
vectors indexed by `T` may already include an unnormalized gluing sum.
The prefactor also applies to projections that vanish. -/
theorem quotient_phase_sum {B : ℕ} (hd : card Q ∣ B) (v : T → D) (c : ℂ) (x : D)
    (hx : x = 0 ∨ ∃ (t : Q → T) (ζ : Q → ℂ), (∀ i, IsOfFinOrder (ζ i)) ∧
      x = c • ∑ i, ζ i • v (t i)) :
    ∃ p : T → ℂ, (∀ t, IsIntegral ℤ ((B : ℂ) * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧
      x = (c * (card Q : ℂ)) • ∑ t, p t • v t := by
  classical
  rcases hx with rfl | ⟨t, ζ, hζ, he⟩
  · exact ⟨0, by simp [isIntegral_zero], by simp, by simp⟩
  obtain ⟨hi, hm⟩ := phase_average ζ hζ
  let a := fun i ↦ (card Q : ℂ)⁻¹ * ζ i
  have hi' : ∀ i, IsIntegral ℤ ((card Q : ℂ)^1 * a i) := by
    simpa only [a, pow_one] using hi
  have hv (i) : ∃ p : T → ℂ, (∀ t, IsIntegral ℤ ((card Q : ℂ)^0 * p t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (p t)‖ ≤ 1) ∧ v (t i) = (1 : ℂ) • ∑ t, p t • v t := by
    refine ⟨fun u ↦ if u = t i then 1 else 0, ?_, ?_, ?_⟩
    · intro u
      by_cases h : u = t i <;> simp [h, isIntegral_one, isIntegral_zero]
    · intro σ
      rw [Finset.sum_eq_single (t i)]
      · simp
      · intro u _ hu
        simp [hu]
      · simp
    · simp
  obtain ⟨p, hp, hmp, heq⟩ := combine_translates (x := fun i ↦ v (t i))
    a v 1 hi' (fun σ ↦ (hm σ).le) hv
  refine ⟨p, ?_, hmp, ?_⟩
  · intro u
    obtain ⟨k, rfl⟩ := hd
    rw [Nat.cast_mul, mul_comm _ (k : ℂ), mul_assoc]
    exact (isIntegral_natCast (R := ℤ) k).mul (by simpa using hp u)
  rw [one_smul] at heq
  rw [he, ← heq, mul_smul, Finset.smul_sum (r := (card Q : ℂ))]
  have hn : (card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
  simp only [a, smul_smul, mul_inv_cancel_left₀ hn]

end Colmez.Seesaw
