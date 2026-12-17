import SharedLean.ScalarRelations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Choose

/-!
# Testing linear relations using integral coefficients
-/
noncomputable section
open Finset
open scoped Classical nonZeroDivisors
namespace SharedLean.ScalarRelations
variable {K ι X : Type*} [Field K] [CharZero K] (u : ι → X → ℚ) (w : ι → K)

def Integral : Prop :=
  ∀ (s : Finset ι) (m : ι → ℤ), (∀ x, ∑ i ∈ s, (m i : ℚ) * u i x = 0) →
    ∑ i ∈ s, (m i : K) * w i = 0

theorem respects_iff_integral : Respects u w ↔ Integral u w := by
  constructor
  · intro h s m hm
    simpa only [map_intCast] using h s (fun i => (m i : ℚ)) hm
  intro h s q hq
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples ℤ⁰ s q
  have hc : ∀ i ∈ s, ∃ a : ℤ, (a : ℚ) = (b.val : ℚ) * q i := by
    intro i hi
    obtain ⟨a,ha⟩ := hb i hi
    change (a : ℚ) = (b.val : ℤ) • q i at ha
    exact ⟨a,by simpa only [zsmul_eq_mul] using ha⟩
  choose! m hm using hc
  have hz (x) : ∑ i ∈ s, (m i : ℚ) * u i x = 0 := by
    rw [← mul_zero (b.val : ℚ),← hq x,Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [hm i hi,mul_assoc]
  have hn : (b.val : K) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  apply mul_left_cancel₀ hn
  rw [mul_zero,← h s m hz,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he := congrArg (algebraMap ℚ K) (hm i hi)
  simp only [map_intCast,map_mul] at he
  rw [he,mul_assoc]

end SharedLean.ScalarRelations
