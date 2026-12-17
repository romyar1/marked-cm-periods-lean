import Lib.Adelic.Adeles.AdditiveCharacter
import ColmezArithmetic.SeparationField

/-!
# An integral imaginary element with prescribed signs

The bounded adelic fundamental domain supplies a simultaneous integral
translation at infinity. Antisymmetrizing this translation and doubling
it preserves the prescribed class modulo 2. This only uses the CM type,
without hypotheses on the different or on stable unramifiedness.
-/

noncomputable section
open New NumberField Metric SharedLean.CM
open scoped Classical
namespace Colmez

variable {E : Type*} [Field E] [CMType E]

/-- Shift an imaginary integer by twice an integral imaginary element,
making its imaginary part positive at every embedding of the given type. -/
theorem positive_imaginary_translate (a : 𝓞 E) (ha : star a = -a) :
    ∃ r : 𝓞 E, star r = -r ∧ (∀ v : InfinitePlace E, 0 < (Φ v (r : E)).im) ∧
      (2 : 𝓞 E) ∣ r - a := by
  obtain ⟨C, -, -, D, hD, -, -, hfund⟩ := exists_hasFundDomain_toAdele (E := E)
  let t : InfinitePlace E → ℂ := fun v => Φ v (a : E) / 4 - ⟨0, C + 1⟩
  obtain ⟨y, hy, -⟩ : ∃! y : E, toAdele.toAddMonoidHom y + (t, 0) ∈ D := hfund (t, 0)
  obtain ⟨hball, hint⟩ := hD hy
  have hy' : algebraMap E (𝔸f E) y ∈ Ô E := by simpa using hint
  let z : 𝓞 E := ⟨y, algebraMap_mem_Ô.mp hy'⟩
  refine ⟨a + 2 * (z - star z), ?_, fun v => ?_, ?_⟩
  · simp [ha]
    ring
  · have hbound : ‖Φ v (z : E) + t v‖ ≤ C :=
      (norm_le_pi_norm _ v).trans (mem_closedBall_zero_iff.mp hball)
    have hlow := neg_le_of_abs_le ((Complex.abs_im_le_norm _).trans hbound)
    have hconj : Φ v (star z : 𝓞 E) = (starRingEnd ℂ) (Φ v (z : E)) :=
      IsCMField.complexEmbedding_complexConj E (Φ v) z
    change 0 < (Φ v ((a : E) + 2 * ((z : E) - ((star z : 𝓞 E) : E)))).im
    rw [map_add, map_mul, map_ofNat, map_sub, hconj]
    simp [t] at hlow ⊢
    linarith
  · simp

/-- The element r₀ from §3, already in the field containing √−7. -/
theorem exists_bottom_imaginary {w : E} (hw : w ^ 2 = -7) :
    ∃ r : 𝓞 E, star r = -r ∧ (∀ v : InfinitePlace E, 0 < (Φ v (r : E)).im) ∧
      (2 : 𝓞 E) ∣ r - 1 := by
  have hw' : w ^ 2 = -((7 : ℕ) : E) := by norm_num; exact hw
  let a : 𝓞 E := ⟨w, IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hw']; exact (isIntegral_natCast 7).neg)⟩
  have ha : star a = -a := RingOfIntegers.ext
    (conjugation_imaginary_sqrt (by decide : 0 < 7) hw')
  have ha' : (2 : 𝓞 E) ∣ a - 1 := by
    let b : 𝓞 E := ⟨(1 + w) / 2, dyadic_integral hw⟩
    refine ⟨b - 1, ?_⟩
    apply RingOfIntegers.ext
    change w - 1 = 2 * ((1 + w) / 2 - 1)
    ring
  obtain ⟨r, hr, hr', hr''⟩ := positive_imaginary_translate a ha
  exact ⟨r, hr, hr', by simpa using dvd_add hr'' ha'⟩

end Colmez
