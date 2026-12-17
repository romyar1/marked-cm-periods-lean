import ColmezArithmetic.SeparationIdeals

/-!
# The fractional-ideal identity for the principal polarization

For every stage we construct I with integral inverse and
(−1/r₀) I conjugate(I) = D⁻¹. Over the fixed bottom field we prove
the same identity without the inverse-integrality requirement.
This is the ideal-theoretic assertion of the theta-line lemma.
-/

noncomputable section
open NumberField New SharedLean.CM FractionalIdeal
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez

variable {E : Type} [Field E] [CMType E]
local notation "Fr" => FractionalIdeal (𝓞 E)⁰ E

/-- Pointwise conjugation of fractional ideals inside the given CM field. -/
def ConjugateIdeals (I J : Fr) : Prop := ∀ x : E, x ∈ I ↔ star x ∈ J

theorem conjugate_integral (J : Ideal (𝓞 E)) :
    ConjugateIdeals (J : Fr) (((conjugation E).val • J : Ideal (𝓞 E)) : Fr) := by
  intro x
  rw [mem_coeIdeal, mem_coeIdeal]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, Ideal.smul_mem_pointwise_smul (conjugation E).val _ J ha, rfl⟩
  · rintro ⟨a, ha, he⟩
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      inv_eq_of_mul_eq_one_left (conjugation E).sq] at ha
    refine ⟨_, ha, ?_⟩
    change star (algebraMap (𝓞 E) E a) = _
    rw [he, star_star]

theorem ConjugateIdeals.div {I I' J J' : Fr} (hI : ConjugateIdeals I I')
    (hJ : ConjugateIdeals J J') (h : J ≠ 0) (h' : J' ≠ 0) :
    ConjugateIdeals (I / J) (I' / J') := by
  intro x
  rw [mem_div_iff_of_ne_zero h, mem_div_iff_of_ne_zero h']
  constructor
  · intro hx y hy
    have hy' := (hJ (star y)).mpr (by rwa [star_star])
    have hh := (hI _).mp (hx _ hy')
    rwa [star_mul, star_star, mul_comm] at hh
  · intro hx y hy
    rw [hI, star_mul, mul_comm]
    exact hx _ ((hJ _).mp hy)

/-- The equation of fractional ideals, expressed with two ideals and
their exact conjugacy relation. -/
def PolarizationIdeal (r : 𝓞 E) (I I' : Fr) : Prop :=
  ConjugateIdeals I I' ∧
    spanSingleton (𝓞 E)⁰ (-1 / (r : E)) * I * I' =
      ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : Fr)⁻¹

private theorem span_inverse (r : 𝓞 E) :
    spanSingleton (𝓞 E)⁰ (-1 / (r : E)) = ((Ideal.span {r} : Ideal (𝓞 E)) : Fr)⁻¹ := by
  rw [← Ideal.span_singleton_neg r, coeIdeal_span_singleton, spanSingleton_inv, map_neg,
    inv_neg, neg_div, one_div]

private theorem conjugate_principal {r : 𝓞 E} (hr : star r = -r) :
    (conjugation E).val • Ideal.span {r} = Ideal.span {r} := by
  rw [Ideal.smul_closure, Set.smul_set_singleton,
    show (conjugation E).val • r = -r from hr, Ideal.span_singleton_neg]

private theorem paired_fractional {A : Ideal (𝓞 E)} (hA : A ≠ ⊥)
    (hs : (conjugation E).val • A = A) (m : ℕ) (hm : m ≠ 0) (h : (m : 𝓞 E) ∈ A)
    (hsep : ∀ p : ℕ, p.Prime → p ∣ m → Separated E p) :
    ∃ I I' : Fr, ConjugateIdeals I I' ∧ I ≠ 0 ∧ I' ≠ 0 ∧ I ≤ 1 ∧ I * I' = (A : Fr) := by
  obtain ⟨J, hJ⟩ := pair_ideal A hA hs fun P hP hp => by
    obtain ⟨p, hpr, hd, ho⟩ := exists_prime_below hP hm (hp h)
    exact hsep p hpr hd P hP ho
  have he : (J : Fr) * (((conjugation E).val • J : Ideal (𝓞 E)) : Fr) = (A : Fr) := by
    rw [← coeIdeal_mul, ← hJ]
  have hn := he.trans_ne (mt coeIdeal_eq_zero.mp hA)
  exact ⟨_, _, conjugate_integral J, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn,
    coeIdeal_le_one, he⟩

/-- If the different is divisible by (r), the integral ideal D/(r)
can be split into conjugate factors before inversion. -/
theorem polarization_of_different {r : 𝓞 E} (hr : star r = -r)
    (hd : Ideal.span {r} ∣ differentIdeal ℤ (𝓞 E)) {m : ℕ} (hm : m ≠ 0)
    (h : (m : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (hsep : ∀ p : ℕ, p.Prime → p ∣ m → Separated E p) :
    ∃ I I' : Fr, I⁻¹ ≤ 1 ∧ PolarizationIdeal r I I' := by
  obtain ⟨A, he⟩ := hd
  have hne : Ideal.span {r} * A ≠ 0 := he ▸ (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  have hs : (conjugation E).val • A = A := by
    have hh := conjugate_different E
    rw [he, smul_mul', conjugate_principal hr] at hh
    exact mul_left_cancel₀ (left_ne_zero_of_mul hne) hh
  rw [he] at h
  obtain ⟨J, J', hJJ, hn, hn', hJ, hj⟩ := paired_fractional (right_ne_zero_of_mul hne)
    hs m hm (Ideal.mul_le_right h) hsep
  have ho : ConjugateIdeals (1 : Fr) 1 := by
    simpa [Ideal.one_eq_top] using conjugate_integral (1 : Ideal (𝓞 E))
  refine ⟨1 / J, 1 / J', by simpa using hJ, ho.div hJJ hn hn', ?_⟩
  rw [span_inverse, he, coeIdeal_mul, ← hj, mul_inv, mul_inv, one_div, one_div, mul_assoc]

/-- The bottom field needs the quotient of two pairs of ideals, since
the different there need not be divisible by (r₀). -/
theorem BottomData.polarization {K : Type} [Field K] [CMType K] (d : BottomData K E) :
    ∃ I I' : Fr, PolarizationIdeal d.r I I' := by
  have hr : d.r ≠ 0 := by
    intro he
    have h := d.positive (Classical.choice inferInstance)
    simp [he] at h
  have hr' : Ideal.span {d.r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hr
  have hsep (p : ℕ) (hp : p.Prime) (h : p ∣ bottomSupport d.r) :=
    d.separated p hp ((d.support p hp).mpr h)
  have hn := Ideal.absNorm_mem (Ideal.span {d.r})
  rw [Ideal.absNorm_span_singleton] at hn
  obtain ⟨I, I', hi, -, -, -, he⟩ := paired_fractional hr' (conjugate_principal d.imaginary) _
    (Int.natAbs_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mp hr)) hn
    (fun p hp h => hsep p hp (dvd_mul_of_dvd_right h _))
  have hm := Ideal.absNorm_mem (differentIdeal ℤ (𝓞 E))
  rw [absNorm_differentIdeal E] at hm
  obtain ⟨J, J', hj, hn, hn', -, hf⟩ := paired_fractional differentIdeal_ne_bot
    (conjugate_different E) _ (Int.natAbs_ne_zero.mpr (discr_ne_zero E)) hm
    (fun p hp h => hsep p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  refine ⟨I / J, I' / J', hi.div hj hn hn', ?_⟩
  rw [span_inverse, mul_assoc, div_mul_div_comm, he, hf, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (mt coeIdeal_eq_zero.mp hr'), one_mul]

/-- The integral-inverse conclusion in every stage of the chosen tower. -/
theorem RefinedBottom.polarization {K F : Type} [Field K] [CMType K] [Field F] [CMType F]
    {d : BottomData K F} (b : RefinedBottom d) [Algebra F E] (x : ℕ)
    [IsCyclotomicExtension {Scales.q b.Q x} F E] :
    ∃ I I' : Fr, I⁻¹ ≤ 1 ∧ PolarizationIdeal (algebraMap (𝓞 F) (𝓞 E) d.r) I I' := by
  have hq := Scales.q_pos b.Q_pos x
  have : NeZero (Scales.q b.Q x) := ⟨hq.ne'⟩
  have hr : star (algebraMap (𝓞 F) (𝓞 E) d.r) = -algebraMap (𝓞 F) (𝓞 E) d.r := by
    change (conjugation E).val • (algebraMap (𝓞 F) (𝓞 E) d.r) = _
    rw [← conjugation_on_integers, show (conjugation F).val • d.r = -d.r from d.imaginary,
      map_neg]
  apply polarization_of_different hr (b.stage_different x)
    (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero F)) hq.ne')
    (Colmez.stage_different F E (n := Scales.q b.Q x))
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · have hs := d.separated p hp ((d.support p hp).mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    exact hs.overfield
  · exact b.stage_separated hp h

end Colmez
