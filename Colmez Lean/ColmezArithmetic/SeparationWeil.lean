import ColmezArithmetic.SeparationIdele

/-!
# Weil data at every marked cyclotomic stage

The fractional ideal and the finite idele are chosen together. In
particular the self-duality equation, the generator valuations and the
denominator estimate refer to one and the same idele.
-/

noncomputable section
open New NumberField SharedLean.CM FractionalIdeal
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez
variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
local notation "Fr" => FractionalIdeal (𝓞 E)⁰ E

/-- The full data with the factor J = I⁻¹, the chosen idele and bounds. -/
structure MarkedWeil (r : 𝓞 E) (m : ℕ) where
  data : WeilData E
  j_eq : data.j = -1 / (r : E)
  integral : data.α⁻¹.val ∈ Ô E
  denominator : (m : 𝔸f E) * data.α.val ∈ Ô E
  J : Ideal (𝓞 E)
  nonzero : J ≠ ⊥
  polarized : PolarizationIdeal r (J : Fr)⁻¹
    ((((conjugation E).val • J : Ideal (𝓞 E)) : Fr)⁻¹)
  generator : ∀ w : FinPlace E,
    Valued.v (data.α.val w) = WithZero.exp (multiplicity w.asIdeal J : ℤ)

private theorem trace_one_integral {r : 𝓞 E} (h : (2 : 𝓞 E) ∣ r - 1) :
    IsIntegral ℤ ((1 - (-(r : E)⁻¹)⁻¹) / 2) := by
  obtain ⟨a, ha⟩ := h
  have he : (r : E) - 1 = 2 * (a : E) := by
    simpa [map_ofNat, RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 E) E) ha
  rw [inv_neg, inv_inv, sub_neg_eq_add, show (1 + (r : E)) / 2 = 1 + (a : E) by
    linear_combination he / 2]
  exact isIntegral_one.add a.property

private theorem positive_negative_inverse {z : ℂ} (h : 0 < z.im) : 0 < (-z⁻¹).im := by
  have hne : z ≠ 0 := by intro he; simp [he] at h
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.mpr hne)

theorem marked_weil_of_factors [StablyUnramified E] [SplittingChar E]
    {r : 𝓞 E} {m : ℕ} (hr : star r = -r)
    (hpos : ∀ w : InfinitePlace E, 0 < (Φ w (r : E)).im)
    (hodd : (2 : 𝓞 E) ∣ r - 1) (hm : (m : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {J : Ideal (𝓞 E)}
    (he : differentIdeal ℤ (𝓞 E) = Ideal.span {r} * (J * ((conjugation E).val • J))) :
    Nonempty (MarkedWeil r m) := by
  have hn : Ideal.span {r} * (J * ((conjugation E).val • J)) ≠ 0 :=
    he ▸ (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  have hJ : J ≠ ⊥ := left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have hJ' : (conjugation E).val • J ≠ (0 : Ideal (𝓞 E)) :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  obtain ⟨α, hi, hd, hv⟩ := inverse_idele_generator hJ
  have hj : star (-(r : E)⁻¹) = -(-(r : E)⁻¹) := by
    rw [star_neg, star_inv₀, ← coe_star_ringOfIntegers, hr]
    simp
  let W : WeilData E :=
    { j := -(r : E)⁻¹
      star_j := hj
      im_pos := fun w => by rw [map_neg, map_inv₀]; exact positive_negative_inverse (hpos w)
      α := α
      self_dual := self_dual_of_factors he hv
      isIntegral_traceOne := trace_one_integral hodd
      υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }
  refine ⟨⟨W, by change -(r : E)⁻¹ = _; rw [neg_div, one_div], hi, ?_, J, hJ, ?_, hv⟩⟩
  · rw [he] at hm
    have hJm : (m : 𝓞 E) ∈ J := Ideal.mul_le_left (Ideal.mul_le_right hm)
    change (m : 𝔸f E) * α.val ∈ Ô E
    simpa only [Algebra.smul_def, map_natCast] using hd _ hJm
  · have ho : ConjugateIdeals (1 : Fr) 1 := by
      simpa [Ideal.one_eq_top] using conjugate_integral (1 : Ideal (𝓞 E))
    have hco := ho.div (conjugate_integral J) (mt coeIdeal_eq_zero.mp hJ) (mt coeIdeal_eq_zero.mp hJ')
    refine ⟨by simpa only [one_div] using hco, ?_⟩
    have hs : spanSingleton (𝓞 E)⁰ (-1 / (r : E)) = ((Ideal.span {r} : Ideal (𝓞 E)) : Fr)⁻¹ := by
      rw [← Ideal.span_singleton_neg r, coeIdeal_span_singleton, spanSingleton_inv, map_neg,
        inv_neg, neg_div, one_div]
    rw [hs, he, coeIdeal_mul, coeIdeal_mul, mul_inv, mul_inv, mul_assoc]

open Scales

/-- The data of the paper's Weil construction exist at each stage. -/
theorem RefinedBottom.marked_weil {d : BottomData K F} (b : RefinedBottom d) [Algebra F E]
    (x : ℕ) [IsCyclotomicExtension {q b.Q x} F E] (h : TypeExtends (algebraMap F E)) :
    Nonempty (MarkedWeil (algebraMap (𝓞 F) (𝓞 E) d.r) ((discr F).natAbs * q b.Q x)) := by
  have : NeZero (q b.Q x) := ⟨(q_pos b.Q_pos x).ne'⟩
  have : StablyUnramified E := b.stably_unramified x
  obtain ⟨χ, -⟩ := b.splitting_character x h
  let r := algebraMap (𝓞 F) (𝓞 E) d.r
  have hr : star r = -r := by
    change (conjugation E).val • (algebraMap (𝓞 F) (𝓞 E) d.r) = _
    rw [← conjugation_on_integers, show (conjugation F).val • d.r = -d.r from d.imaginary,
      map_neg]
  have hpos (w : InfinitePlace E) : 0 < (Φ w (r : E)).im := by
    change 0 < ((Φ w).comp (algebraMap F E) (d.r : F)).im
    rw [h.chosen]
    exact d.positive _
  have hodd : (2 : 𝓞 E) ∣ r - 1 := by
    simpa [r, map_ofNat] using map_dvd (algebraMap (𝓞 F) (𝓞 E)) d.odd
  have hmem := Colmez.stage_different F E (n := q b.Q x)
  have hm := Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero F)) (NeZero.ne (q b.Q x))
  obtain ⟨J, hJ⟩ := different_factors hr (b.stage_different x) hm hmem fun p hp hd => by
    rcases hp.dvd_mul.mp hd with h | h
    · have hs := d.separated p hp ((d.support p hp).mpr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
      exact hs.overfield
    · exact b.stage_separated hp h
  exact marked_weil_of_factors hr hpos hodd hmem hJ

end Colmez
