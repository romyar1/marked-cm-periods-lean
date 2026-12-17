import ColmezArithmetic.SeparationTateApproximation
import ColmezArithmetic.SeparationTateRaw
import ColmezArithmetic.SeparationTateIdelic

/-!
# From the bottom Weil pairing to a normalized Tate transport

Strong approximation enforces the dyadic condition. The quotient of
polarized generators by CM norms then supplies a minimizing choice.
Both changes are by explicit nonzero scalars in the bottom field.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.RawTate
variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
    [Algebra F E] [W : WeilData E] {σ : ℂ ≃+* ℂ} (R : RawTate F E σ)

set_option maxHeartbeats 700000 in
theorem adjust (d : BottomData K F) :
    ∃ (T : Tate E σ) (u : (𝔸f F)ˣ), R.ChangesTo T ∧ finAdeleIncl F E u.val = T.u.val ∧
      u.val ∈ Ô F := by
  obtain ⟨r,v,y,hr,hv,hy⟩ := normalized_idele d σ R.u
  let a := algebraMap F E r
  let u := principalIdele (Units.mk0 r hr) * R.u
  let U := Units.map (finAdeleIncl F E).toMonoidHom u
  have hu : u.val = v.val := hv
  have hU : U.val = algebraMap E (𝔸f E) a * finAdeleIncl F E R.u.val := by
    change adeleMap (algebraMap F E) (algebraMap F (𝔸f F) r * R.u.val) = _
    rw [map_mul,adeleMap_algebraMap]
  have hn : U.val * star U.val =
      (cyclotomic E σ).val.val * algebraMap E (𝔸f E) (a * star a * R.t) := by
    rw [hU,star_mul',star_algebraMap_finAdele,map_mul,map_mul]
    linear_combination algebraMap E (𝔸f E) a * algebraMap E (𝔸f E) (star a) * R.norm
  have hm : (cyclotomic E σ).val.val * algebraMap E (𝔸f E) (a * star a * R.t) =
      (cyclotomic E σ).val.val + 4 * finAdeleIncl F E y.val := by
    rw [← hn,← cyclotomic_inclusion F E]
    have hf : v.val * star v.val = (cyclotomic F σ).val.val + 4 * y.val :=
      congrArg (fun x : Ô F => x.val) hy
    have he := congrArg (adeleMap (algebraMap F E)) hf
    rw [map_mul,adeleMap_star,map_add,map_mul,map_ofNat] at he
    change finAdeleIncl F E u.val * star (finAdeleIncl F E u.val) = _
    rw [hu]
    exact he
  obtain ⟨e,he⟩ := congruence (ε := cyclotomic E σ)
    (y := finAdeleIncl F E y.val) ((adeleMap_mem_Ô _).mpr y.property) hm
  have ha : a ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hr
  refine ⟨⟨_,U,hn,R.positive_rescale ha,e,he⟩,u,⟨r,hr,hU,?_⟩,rfl,hu.symm ▸ v.property⟩
  change a * star a * R.t = algebraMap F E (r * star r) * R.t
  rw [map_mul,map_star_CM]

theorem normalized [IsGalois F E] (d : BottomData K F) :
    ∃ (T : Tate E σ) (p : BottomFactor F), R.ChangesTo T ∧ p.Minimal ∧
      T.t = algebraMap F E p.t := by
  obtain ⟨S,u,⟨r,hr,hs,ht⟩,hu,_⟩ := R.adjust d
  obtain ⟨T,p,⟨z,hz,hv,hw⟩,hp,he⟩ := S.minimal_of_idele hu
  refine ⟨T,p,⟨z*r,mul_ne_zero hz hr,?_,?_⟩,hp,he⟩
  · rw [hv,hs,map_mul,map_mul,mul_assoc]
  · rw [hw,ht,star_mul',map_mul,map_mul,map_mul,map_mul,map_mul]
    ring

end Colmez.Vacuum.RawTate
