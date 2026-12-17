import ColmezArithmetic.SeparationTateDescent

/-!
# The unnormalized polarized Tate transport

Only the finite idele lies over the bottom field. Its polarized
multiplier is allowed to be an arbitrary stage element, with no
integrality or congruence condition.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum

structure RawTate (F E : Type) [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    [W : WeilData E] (σ : ℂ ≃+* ℂ) where
  u : (𝔸f F)ˣ
  t : E
  norm : finAdeleIncl F E u.val * star (finAdeleIncl F E u.val) =
    (cyclotomic E σ).val.val * algebraMap E (𝔸f E) t
  positive : ∀ w : InfinitePlace E, 0 < (σ (Φ w (W.j / t))).im

namespace RawTate
variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    [W : WeilData E] {σ : ℂ ≃+* ℂ} (R : RawTate F E σ)

def ChangesTo (T : Tate E σ) : Prop :=
  ∃ z : F, z ≠ 0 ∧ T.u.val = algebraMap E (𝔸f E) (algebraMap F E z) * finAdeleIncl F E R.u.val ∧
    T.t = algebraMap F E (z * star z) * R.t

theorem positive_rescale {r : E} (hr : r ≠ 0) (w : InfinitePlace E) :
    0 < (σ (Φ w (W.j / (r * star r * R.t)))).im := by
  let φ := (σ : ℂ →+* ℂ).comp (Φ w)
  have hh : 0 < (φ (W.j / R.t)).im := R.positive w
  have hp := Complex.normSq_pos.mpr ((map_ne_zero φ).mpr hr)
  change 0 < (φ (W.j / (r * star r * R.t))).im
  rw [div_mul_eq_div_div_swap,map_div₀,map_mul,map_star_complex,Complex.star_def,
    Complex.mul_conj,Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_div,
    sub_zero]
  exact div_pos (mul_pos hh hp) (Complex.normSq_pos.mpr (by exact_mod_cast hp.ne'))

omit W in
theorem congruence {ε : (Ô E)ˣ} {y : 𝔸f E} (hy : y ∈ Ô E) {t : E}
    (ht : ε.val.val * algebraMap E (𝔸f E) t = ε.val.val + 4 * y) :
    ∃ d : 𝓞 E, t - 1 = 4 * (d : E) := by
  have hu : IsUnit (4 : 𝔸f E) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (4 : E) ≠ 0)).map (algebraMap E (𝔸f E))
  have hv : 4 * algebraMap E (𝔸f E) ((t - 1) / 4) = algebraMap E (𝔸f E) t - 1 := by
    simpa only [map_mul,map_sub,map_one,map_ofNat] using
      congrArg (algebraMap E (𝔸f E)) (show 4 * ((t - 1) / 4) = t - 1 by ring)
  have hε : ε⁻¹.val.val * ε.val.val = 1 := congrArg (fun x : Ô E => x.val) ε.inv_mul
  have he : algebraMap E (𝔸f E) ((t - 1) / 4) = ε⁻¹.val.val * y := by
    apply hu.mul_right_inj.mp
    rw [hv]
    linear_combination ε⁻¹.val.val * ht - (algebraMap E (𝔸f E) t - 1) * hε
  have hi : IsIntegral ℤ ((t - 1) / 4) := algebraMap_mem_Ô.mp (he.symm ▸ mul_mem ε⁻¹.val.property hy)
  refine ⟨⟨_,hi⟩,?_⟩
  change t - 1 = 4 * ((t - 1) / 4)
  ring

end RawTate
end Colmez.Vacuum
