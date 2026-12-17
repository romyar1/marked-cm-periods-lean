import SharedLean.CM.BalancedClearer
import ColmezArithmetic.TerminalHalf

/-!
# An integral multiplier for the induced half

First separate the two sets of primes by the Chinese remainder theorem.
Taking a power makes the product with the conjugate divisible by N,
even without a formula for the factorization of that rational prime.
-/
noncomputable section
open New New.IsSplitLevel NumberField Finset SharedLean.CM
open scoped Classical
namespace Colmez.Terminal
variable {E : Type} [Field E] [CMType E] {P : Finset (FinPlace E)}
    {N : ℕ} [hp : Fact N.Prime] [Λ : IsSplitLevel P N]

private theorem crt_half (P : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime] :
    ∃ u : 𝓞 E, ∀ w : FinPlace E, (N : 𝓞 E) ∈ w.asIdeal → (u ∈ w.asIdeal ↔ star w ∈ P) := by
  let S := finPlacesAbove E N
  have hc : Pairwise (Function.onFun IsCoprime fun w : S => w.1.asIdeal) := by
    intro w v h
    exact Ideal.isCoprime_iff_sup_eq.mpr (w.1.isMaximal.coprime_of_ne v.1.isMaximal
      (fun he => h (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext he))))
  obtain ⟨u,hu⟩ := Ideal.exists_forall_sub_mem_ideal hc (fun w : S =>
    if star w.val ∈ P then (0 : 𝓞 E) else 1)
  refine ⟨u,fun w hw => ?_⟩
  have h₀ := hu ⟨w,(mem_finPlacesAbove_iff (Fact.out : N.Prime)).mpr hw⟩
  by_cases h : star w ∈ P
  · simpa [h] using h₀
  · simp only [h,↓reduceIte] at h₀
    exact iff_of_false (fun he => w.isPrime.one_notMem (by
      simpa using w.asIdeal.sub_mem he h₀)) h

private theorem prime_ne_bot {I : Ideal (𝓞 E)} (h : (N : 𝓞 E) ∈ I) : I ≠ ⊥ := by
  intro he
  rw [he,Ideal.mem_bot] at h
  exact Nat.cast_ne_zero.mpr hp.out.ne_zero h

theorem half_representative (P : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime]
    [hP : IsSplitLevel P N] :
    ∃ u t : 𝓞 E, SelectsHalf N u ∧ u * star u = N * t ∧
      ∀ w : FinPlace E, (N : 𝓞 E) ∈ w.asIdeal → (u ∈ w.asIdeal ↔ star w ∈ P) := by
  obtain ⟨u,hu⟩ := crt_half P N
  have hs (w : FinPlace E) (hw : (N : 𝓞 E) ∈ w.asIdeal) :
      u ∈ w.asIdeal ↔ star u ∉ w.asIdeal := by
    have hw' : (N : 𝓞 E) ∈ (star w).asIdeal := by simpa [mem_star_place] using hw
    rw [← mem_star_place,hu w hw,hu (star w) hw',star_star]
    exact ⟨fun h h' => hP.star_notMem w h' h,
      fun h => ((hP.natCast_mem_iff w).mp hw).resolve_left h⟩
  have hr : u * star u ∈ (Ideal.span {(N : 𝓞 E)}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro I ⟨hI,hi⟩
    have hm := (Ideal.span_singleton_le_iff_mem _).mp hI
    let w : FinPlace E := ⟨I,hi,prime_ne_bot hm⟩
    exact hi.mul_mem_iff_mem_or_mem.mpr (or_iff_not_imp_right.mpr (hs w hm).mpr)
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hr
  let j := k+1
  have hj : (u * star u) ^ j ∈ Ideal.span {(N : 𝓞 E)} := by
    rw [show j = k+1 from rfl,pow_succ]
    exact Ideal.mul_mem_right _ _ hk
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hj
  refine ⟨u ^ j,t,?_,by rw [star_pow,← mul_pow]; exact ht,?_⟩
  · intro I hi hm
    let w : FinPlace E := ⟨I,hi.isPrime,prime_ne_bot hm⟩
    rw [star_pow,hi.isPrime.pow_mem_iff_mem j (Nat.succ_pos _),
      hi.isPrime.pow_mem_iff_mem j (Nat.succ_pos _)]
    exact hs w hm
  · intro w hw
    rw [w.isPrime.pow_mem_iff_mem j (Nat.succ_pos _)]
    exact hu w hw

end Colmez.Terminal
