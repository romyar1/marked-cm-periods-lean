import ColmezArithmetic.SeparationTateFinite
import ColmezArithmetic.SeparationVacuumTate

/-!
# Changing the bottom scalar in a polarized Tate transport

The finite idele is multiplied by a diagonal element of the bottom
field. Its CM norm multiplies the polarized generator. At each
transported archimedean place the same norm is strictly positive.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.Tate
variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E]
  [W : WeilData E] {σ : ℂ ≃+* ℂ} (T : Tate E σ)

theorem positive_rescale {r : E} (hr : r ≠ 0) (w : InfinitePlace E) :
    0 < (σ (Φ w (W.j / (r * star r * T.t)))).im := by
  let φ := (σ : ℂ →+* ℂ).comp (Φ w)
  have hh : 0 < (φ (W.j / T.t)).im := T.positive w
  have hp := Complex.normSq_pos.mpr ((map_ne_zero φ).mpr hr)
  change 0 < (φ (W.j / (r * star r * T.t))).im
  rw [div_mul_eq_div_div_swap,map_div₀,map_mul,map_star_complex,Complex.star_def,
    Complex.mul_conj,Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_div,
    sub_zero]
  exact div_pos (mul_pos hh hp) (Complex.normSq_pos.mpr (by exact_mod_cast hp.ne'))

def Rescaled (F : Type) [Field F] [CMType F] [Algebra F E] (S : Tate E σ) : Prop :=
  ∃ z : F, z ≠ 0 ∧ S.u.val = algebraMap E (𝔸f E) (algebraMap F E z) * T.u.val ∧
    S.t = algebraMap F E (z * star z) * T.t

variable [Algebra F E]

theorem rescale {x y : BottomFactor F} (ht : T.t = algebraMap F E x.t) {z : F} (hz : z ≠ 0)
    (he : (y.t : F) = z * star z * x.t) :
    ∃ S : Tate E σ, T.Rescaled F S ∧ S.t = algebraMap F E y.t := by
  let r := algebraMap F E z
  have hr : r ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hz
  let u := Units.map (algebraMap E (𝔸f E)).toMonoidHom (Units.mk0 r hr) * T.u
  have hn : u.val * star u.val =
      (cyclotomic E σ).val.val * algebraMap E (𝔸f E) (r * star r * T.t) := by
    change (algebraMap E (𝔸f E) r * T.u.val) * star (algebraMap E (𝔸f E) r * T.u.val) = _
    rw [star_mul',star_algebraMap_finAdele,map_mul,map_mul]
    linear_combination algebraMap E (𝔸f E) r * algebraMap E (𝔸f E) (star r) * T.norm
  have hy : algebraMap F E y.t = r * star r * T.t := by
    rw [he,map_mul,map_mul,map_star_CM,ht]
  obtain ⟨d,hd⟩ := y.congruent
  have hc : r * star r * T.t - 1 = 4 * ((algebraMap (𝓞 F) (𝓞 E) d : 𝓞 E) : E) := by
    rw [← hy]
    change algebraMap F E (y.t : F) - 1 = 4 * algebraMap F E (d : F)
    have hc' : (y.t : F) - 1 = 4 * (d : F) := by
      simpa only [map_sub,map_one,map_mul,map_ofNat] using congrArg (algebraMap (𝓞 F) F) hd
    simpa only [map_sub,map_one,map_mul,map_ofNat] using congrArg (algebraMap F E) hc'
  refine ⟨⟨_,u,hn,T.positive_rescale hr,_,hc⟩,⟨z,hz,rfl,?_⟩,hy.symm⟩
  change r * star r * T.t = algebraMap F E (z * star z) * T.t
  rw [map_mul,map_star_CM]

end Colmez.Vacuum.Tate
