import ColmezArithmetic.TateScalarDescent
import ColmezArithmetic.SeparationTateReduction

/-!
# Normalizing a polarized Tate scalar over the stage field

First descend the class of the scalar using rational intertwiners.
The bottom adjustment and minimization then produce a single stage
scalar, retaining both the finite and the archimedean change of scale.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.RawTate
variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
    [Algebra F E] [IsGalois F E] [W : WeilData E] {σ : ℂ ≃+* ℂ} (R : RawTate E E σ)

theorem over_bottom (h : TateIntertwines F R.u) :
    ∃ (S : RawTate F E σ) (r : Eˣ),
      finAdeleIncl F E S.u.val = algebraMap E (𝔸f E) r.val * R.u.val ∧
      S.t = r.val * star r.val * R.t := by
  obtain ⟨r,b,hb⟩ := h.descend
  have hn : R.u.val * star R.u.val =
      (cyclotomic E σ).val.val * algebraMap E (𝔸f E) R.t := by
    have H := R.norm
    change adeleMap (RingHom.id E) R.u.val * star (adeleMap (RingHom.id E) R.u.val) = _ at H
    rwa [adeleMap_id] at H
  have hN : finAdeleIncl F E b.val * star (finAdeleIncl F E b.val) =
      (cyclotomic E σ).val.val * algebraMap E (𝔸f E) (r.val * star r.val * R.t) := by
    rw [hb,star_mul',star_algebraMap_finAdele,map_mul,map_mul]
    linear_combination algebraMap E (𝔸f E) r.val * algebraMap E (𝔸f E) (star r.val) * hn
  exact ⟨⟨b,_,hN,R.positive_rescale r.ne_zero⟩,r,hb,rfl⟩

theorem normalized_of_intertwines (h : TateIntertwines F R.u) (d : BottomData K F) :
    ∃ (T : Tate E σ) (p : BottomFactor F) (q : E), q ≠ 0 ∧
      T.u.val = algebraMap E (𝔸f E) q * R.u.val ∧ T.t = q * star q * R.t ∧
      p.Minimal ∧ T.t = algebraMap F E p.t := by
  obtain ⟨S,r,hr,ht⟩ := R.over_bottom h
  obtain ⟨T,p,⟨z,hz,hv,hw⟩,hm,he⟩ := S.normalized d
  refine ⟨T,p,algebraMap F E z * r.val,mul_ne_zero ((map_ne_zero _).mpr hz) r.ne_zero,
    ?_,?_,hm,he⟩
  · rw [hv,hr,map_mul,mul_assoc]
  · rw [hw,ht,star_mul',map_mul,map_star_CM]
    ring

end Colmez.Vacuum.RawTate
