import ColmezArithmetic.SeparationVacuumFrame
import Lib.Weil.DualPair.GaloisLawTo

/-!
# A single integral similitude separating every Taylor coefficient

At every marked place the Cayley transform of a positive skew
element has positive imaginary part. In degree two a conjugate
pair would have opposite imaginary parts. In every other degree
the absolute values already separate the eigenvalues.
-/

noncomputable section
open New NumberField MvPowerSeries
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum
variable {E : Type} [Field E] [CMType E]

private theorem positive_cayley {z : ℂ} (h : 0 < z.im) :
    0 < ((1 + z) / (1 - z)).im := by
  have hz : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro he; rw [← he, Complex.one_im] at h; exact h.false)
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr hz)
  simp only [Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.one_im]
  nlinarith

private theorem clear_cayley (z : E) : ∃ b : ℕ, 1 < b ∧ IsIntegral ℤ ((b : E) * z) := by
  obtain ⟨n,hn,h⟩ := exists_forall_mul_mem_Ô fun _ : Unit => algebraMap E (𝔸f E) z
  refine ⟨n+n, by omega, algebraMap_mem_Ô.mp ?_⟩
  rw [map_mul, map_natCast, Nat.cast_add, add_mul]
  exact add_mem (h ()) (h ())

structure Similitude (E : Type) [Field E] [CMType E] where
  a : 𝓞 E
  b : ℕ
  large : 1 < b
  norm : (a : E) * star (a : E) = ((b ^ 2 : ℕ) : E)
  positive : ∀ w : InfinitePlace E, 0 < (Φ w (a : E)).im

theorem similitude_of_skew {r : E} (hr : star r = -r)
    (hp : ∀ w : InfinitePlace E, 0 < (Φ w r).im) : Nonempty (Similitude E) := by
  obtain ⟨b,hb,hi⟩ := clear_cayley ((1 + r) / (1 - r))
  have hsub : 1 - r ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    intro he
    have := hp w
    rw [← sub_eq_zero.mp he, map_one, Complex.one_im] at this
    exact this.false
  have hadd : 1 + r ≠ 0 := by
    simpa only [star_sub, star_one, hr, sub_neg_eq_add] using star_ne_zero.mpr hsub
  refine ⟨⟨⟨_,hi⟩,b,hb,?_,fun w => ?_⟩⟩
  · change (b : E) * ((1 + r) / (1 - r)) * star ((b : E) * ((1 + r) / (1 - r))) = _
    rw [star_mul', star_natCast, star_div₀, star_add, star_sub, star_one, hr, ← sub_eq_add_neg,
      sub_neg_eq_add, Nat.cast_pow]
    field_simp
  · change 0 < (Φ w ((b : E) * ((1 + r) / (1 - r)))).im
    rw [map_mul, map_natCast, map_div₀, map_add, map_sub, map_one, Complex.mul_im,
      Complex.natCast_im, Complex.natCast_re, zero_mul, add_zero]
    exact mul_pos (by positivity) (positive_cayley (hp w))

theorem similitude [W : WeilData E] : Nonempty (Similitude E) :=
  similitude_of_skew W.star_j W.im_pos

namespace Similitude
variable (A : Similitude E)

def eigen (w : InfinitePlace E) : ℂ := Φ w (A.a : E)

theorem norm_eigen (w : InfinitePlace E) : A.eigen w * star (A.eigen w) = ((A.b ^ 2 : ℕ) : ℂ) := by
  rw [eigen, ← map_star_complex, ← map_mul, A.norm, map_natCast]

theorem separating : Separating A.eigen (A.b ^ 2) := by
  refine separating_of_norm (one_lt_pow₀ A.large (by decide)) (fun w => ?_) (fun i j => ?_)
  · have h := congrArg Complex.re (A.norm_eigen w)
    simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.natCast_re] using h
  · intro he
    have hi : A.eigen i ≠ 0 := fun h => by
      have hp : 0 < (A.eigen i).im := A.positive i
      rw [h, Complex.zero_im] at hp
      exact hp.false
    have hj := mul_left_cancel₀ hi (he.trans (A.norm_eigen i).symm)
    have hp : 0 < (A.eigen j).im := A.positive j
    rw [hj, Complex.star_def, Complex.conj_im] at hp
    exact (neg_neg_of_pos (show 0 < (A.eigen i).im from A.positive i)).not_ge hp.le

theorem transport (σ : ℂ →+* ℂ) {F G U : MvPowerSeries (InfinitePlace E) ℂ}
    (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1) (hu : U.constantCoeff = 1)
    (ef : rescale A.eigen F = U * F ^ (A.b ^ 2))
    (eg : rescale (σ ∘ A.eigen) G = U.map σ * G ^ (A.b ^ 2)) : F.map σ = G :=
  frame_transport σ A.separating hf hg hu ef eg

end Similitude
end Colmez.Vacuum
