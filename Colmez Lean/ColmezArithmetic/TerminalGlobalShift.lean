import ColmezArithmetic.TerminalBalanced
import ColmezArithmetic.TerminalHalfClear

/-!
# Clearing every allowed terminal translate

On the induced half the adjoint of δ is a unit. Multiplication by
δ therefore clears a simple pole there, since the relative norm is
a multiple of the rational prime. On the opposite half δ is integral
and there was no pole.
-/
noncomputable section
open New NumberField Valued Finset
open scoped Classical
namespace Colmez.Terminal
variable {E I : Type} [Field E] [CMType E] {N m : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) {δ : 𝓞 E}

theorem adjoint_not_mem (hu : ∀ i : InfinitePlace E, ‖ι (Φ i (star (δ : E)))‖ = 1)
    {w : FinPlace E} (hw : star w ∈ weightPlaces E ι) : star δ ∉ w.asIdeal := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hw
  rw [weight_place,star_inj] at hi
  rw [← hi,mem_placeOfEmb,coe_star_ringOfIntegers]
  exact not_lt.mpr (hu i).ge

omit [Fact N.Prime] in
theorem unit_component (w : FinPlace E) (a : 𝓞 E) (ha : a ∉ w.asIdeal) :
    v (evalAt w (algebraMap E (𝔸f E) (a : E))) = 1 :=
  (show v (evalAt w (algebraMap E (𝔸f E) (a : E))) = w.intValuation a from
    v_algebraMap_eq_intValuation _).trans (w.intValuation_eq_one_iff.mpr ha)

set_option maxHeartbeats 650000 in
theorem global_period (hd : δ * star δ = ((N * m : ℕ) : 𝓞 E) ^ 2)
    (hu : ∀ i : InfinitePlace E, ‖ι (Φ i (star (δ : E)))‖ = 1)
    {x : I → 𝔸f E} (hx : x ∈ localPeriods I N (halfClear (weightPlaces E ι) N)) :
    x ∈ localPeriods I N (algebraMap E (𝔸f E) (δ : E)) := by
  intro i w hw
  have hi := hx i w hw
  by_cases h : star w ∈ weightPlaces E ι
  · have hv := unit_component w (star δ) (adjoint_not_mem ι hu h)
    rw [coe_star_ringOfIntegers] at hv
    have h₁ : v (evalAt w ((N : 𝔸f E) * x i)) ≤ 1 := by
      simpa [halfClear,star_idem,h] using hi
    have he : algebraMap E (𝔸f E) (star (δ : E)) * algebraMap E (𝔸f E) (δ : E) =
        (N * m ^ 2 : 𝔸f E) * N := by
      rw [mul_comm,← map_mul,← coe_star_ringOfIntegers]
      change algebraMap E (𝔸f E) ((δ * star δ : 𝓞 E) : E) = _
      rw [hd]
      push_cast
      ring
    have h₂ := mem_Ô.mp (show (N * m ^ 2 : 𝔸f E) ∈ Ô E from
      mul_mem (natCast_mem _ _) (pow_mem (natCast_mem _ _) _)) w
    rw [← one_mul (v _),← hv,← map_mul,← map_mul,← mul_assoc,he,mul_assoc,map_mul,map_mul,hv]
    exact (mul_le_of_le_one_left zero_le h₂).trans h₁
  · have h₁ : v (evalAt w (x i)) ≤ 1 := by simpa [halfClear,star_idem,h] using hi
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le (mem_Ô.mp (coe_mem_Ô δ) w)).trans h₁

end Colmez.Terminal
