import ColmezArithmetic.TateScalarReduction

/-!
# A single normalization for every lift of a complex embedding

The rational rescaling only uses one lift. Other lifts have their
own finite scalars and cyclotomic multipliers. Equality of the
polarizer ratio suffices to keep the archimedean coordinates and
the minimizing bottom factor unchanged.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
    [Algebra F E] [W : WeilData E]

structure ChartScale (F E : Type) [Field F] [CMType F] [Field E] [CMType E] [Algebra F E]
    (t : E) where
  q : E
  ne : q ≠ 0
  p : BottomFactor F
  minimal : p.Minimal
  norm : q * star q * t = algebraMap F E p.t
  d : 𝓞 E
  congruent : q * star q * t - 1 = 4 * (d : E)

variable {σ : ℂ ≃+* ℂ} (R : RawTate E E σ)

theorem RawTate.chart_scale [IsGalois F E] (d : BottomData K F) (h : TateIntertwines F R.u) :
    Nonempty (ChartScale F E R.t) := by
  obtain ⟨T,p,q,hq,_,ht,hp,he⟩ := R.normalized_of_intertwines h d
  exact ⟨⟨q,hq,p,hp,ht.symm.trans he,T.d,by rw [← ht,T.congruent]⟩⟩

namespace ChartScale
variable {t : E} (b : ChartScale F E t) (ht : R.t = t)

def transport (ht : R.t = t) : Tate E σ where
  t := b.q * star b.q * t
  u := principalIdele (Units.mk0 b.q b.ne) * R.u
  norm := by
    have h := R.norm
    change adeleMap (RingHom.id E) R.u.val * star (adeleMap (RingHom.id E) R.u.val) = _ at h
    rw [adeleMap_id,ht] at h
    change (algebraMap E (𝔸f E) b.q * R.u.val) * star (algebraMap E (𝔸f E) b.q * R.u.val) = _
    rw [star_mul',star_algebraMap_finAdele,map_mul,map_mul]
    linear_combination algebraMap E (𝔸f E) b.q * algebraMap E (𝔸f E) (star b.q) * h
  positive := by have hp := R.positive_rescale b.ne; rw [ht] at hp; exact hp
  d := b.d
  congruent := b.congruent

theorem transport_t : (b.transport R ht).t = algebraMap F E b.p.t := b.norm

theorem transport_u : (b.transport R ht).u.val = algebraMap E (𝔸f E) b.q * R.u.val := rfl

end ChartScale

theorem uniform_scales [IsGalois F E] (d : BottomData K F)
    {ι : Type*} (e : (ℂ ≃+* ℂ) → ι) (lift : ι → (ℂ ≃+* ℂ)) (he : Function.RightInverse lift e)
    (S : ∀ ρ, RawTate E E ρ) (t : ι → E) (ht : ∀ ρ, (S ρ).t = t (e ρ))
    (h : ∀ i, TateIntertwines F (S (lift i)).u) :
    Nonempty (∀ i, ChartScale F E (t i)) := by
  have hx (i : ι) : Nonempty (ChartScale F E (t i)) := by
    have hi : (S (lift i)).t = t i := (ht _).trans (congrArg t (he i))
    rw [← hi]
    exact (S _).chart_scale d (h i)
  exact ⟨fun i => (hx i).some⟩

end Colmez.Vacuum
