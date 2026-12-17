import ColmezArithmetic.SeparationTateIdeal

/-!
# Removing denominators from a factorization of a CM norm ideal

If the product of I and its conjugate J is integral, replace I by
(I + IJ)/(I + 1). The numerator is contained in the denominator.
The two conjugate denominators cancel in the product.
-/
noncomputable section
open New NumberField FractionalIdeal SharedLean.CM
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez
variable {F : Type} [Field F] [CMType F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

theorem ConjugateIdeals.add {I I' J J' : FI} (hi : ConjugateIdeals I I')
    (hj : ConjugateIdeals J J') : ConjugateIdeals (I+J) (I'+J') := by
  intro x
  rw [FractionalIdeal.mem_add,FractionalIdeal.mem_add]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,(hi a).mp ha,_,(hj b).mp hb,(star_add _ _).symm⟩
  · rintro ⟨a,ha,b,hb,he⟩
    exact ⟨star a,(hi _).mpr (by rwa [star_star]),star b,(hj _).mpr (by rwa [star_star]),
      by rw [← star_add,he,star_star]⟩

namespace Vacuum.BottomFactor

omit [CMType F] in
private theorem add_one_ne (I : FI) : I + 1 ≠ 0 := by
  intro he
  have h : (1 : FI) ≤ I + 1 := le_sup_right
  rw [he] at h
  exact one_ne_zero (le_bot_iff.mp h)

private theorem paired_quotient (I J : FI) :
    (I + I*J) / (I+1) * ((J + I*J) / (J+1)) = I*J := by
  rw [div_mul_div_comm,div_eq_iff (mul_ne_zero (add_one_ne I) (add_one_ne J))]
  ring

theorem integral_pair {I J : FI} (hc : ConjugateIdeals I J) {t : 𝓞 F} (ht : t ≠ 0)
    (hr : star t = t) (he : I * J = (Ideal.span {t} : Ideal (𝓞 F))) :
    ∃ b : (Ideal (𝓞 F))⁰, b.val * ((conjugation F).val • b.val) = Ideal.span {t} := by
  have h1 : ConjugateIdeals (1 : FI) 1 := by
    have h := conjugate_integral (1 : Ideal (𝓞 F))
    rw [smul_one,Ideal.one_eq_top,coeIdeal_top] at h
    exact h
  have hp : ConjugateIdeals (I*J) (I*J) := by
    rw [he]
    have h := conjugate_integral (Ideal.span {t} : Ideal (𝓞 F))
    rwa [Ideal.smul_closure,Set.smul_set_singleton,
      show (conjugation F).val • t = t from hr] at h
  have hq := (hc.add hp).div (hc.add h1) (add_one_ne I) (add_one_ne J)
  have hint : (I + I * J) / (I + 1) ≤ 1 := by
    have h : I + I * J ≤ I + 1 := sup_le_sup_left (he.le.trans coeIdeal_le_one) I
    rw [div_eq_mul_inv]
    exact (mul_le_mul_left h (I+1)⁻¹).trans_eq (mul_inv_cancel₀ (add_one_ne I))
  obtain ⟨b,hb⟩ := le_one_iff_exists_coeIdeal.mp hint
  have hs : ((J + I*J) / (J+1)) = (((conjugation F).val • b : Ideal (𝓞 F)) : FI) := by
    ext a
    rw [← star_star a,← hq,← hb,conjugate_integral b]
  have hmul : b * ((conjugation F).val • b) = Ideal.span {t} := by
    apply coeIdeal_injective (K := F)
    change ((b * ((conjugation F).val • b) : Ideal (𝓞 F)) : FI) = (Ideal.span {t} : Ideal (𝓞 F))
    rw [coeIdeal_mul,hb,← hs,paired_quotient,he]
  have hn : b ≠ 0 := left_ne_zero_of_mul (hmul.trans_ne (Ideal.span_singleton_eq_bot.not.mpr ht))
  exact ⟨⟨b,mem_nonZeroDivisors_of_ne_zero hn⟩,hmul⟩

theorem polarized_of_idelic {u : (𝔸f F)ˣ} {ε : (Ô F)ˣ} {t : 𝓞 F} (ht : t ≠ 0)
    (hr : star t = t) (he : u.val * star u.val = ε.val.val * algebraMap F (𝔸f F) (t : F)) :
    ∃ b : (Ideal (𝓞 F))⁰, b.val * ((conjugation F).val • b.val) = Ideal.span {t} := by
  obtain ⟨I,J,hc,h⟩ := fractional_of_idelic (ε := ε) ht he
  exact integral_pair hc ht hr h

end Vacuum.BottomFactor
end Colmez
