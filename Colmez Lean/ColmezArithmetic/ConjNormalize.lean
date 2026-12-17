/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePolarizer.lean, lines 228–247 (trace-one comparison),
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationTateRaw
import ColmezArithmetic.SeparationTateApproximation
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Normalize an arbitrary conjugate period ideal at two
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
variable {E : Type} [Field E] [CMType E] [W : WeilData E] {ρ : ℂ ≃+* ℂ}

/-- The given integral trace-one scalar supplies the dyadic norm solution, including
when the period ideal is not descended from the bottom field. -/
private theorem dyadic (E : Type) [Field E] [CMType E] [WeilData E]
    (ρ : ℂ ≃+* ℂ) : ∃ w y : Ô E, w * star w = (cyclotomic E ρ).val + 4 * y := by
  let a := algebraMap (𝓞 E) (Ô E) (traceOneStarInt E)
  have ha : a + star a = 1 := by
    apply Subtype.ext
    change algebraMap E (𝔸f E) ((traceOneStarInt E : 𝓞 E) : E) +
      star (algebraMap E (𝔸f E) ((traceOneStarInt E : 𝓞 E) : E)) = 1
    rw [star_algebraMap_finAdele, ← map_add]
    have h : ((traceOneStarInt E : 𝓞 E) : E) + star ((traceOneStarInt E : 𝓞 E) : E) = 1 :=
      congrArg (fun a : 𝓞 E => (a : E)) (show traceOneStarInt E + star (traceOneStarInt E) = 1 by
        rw [star_traceOneStarInt, add_sub_cancel])
    rw [h,map_one]
  obtain ⟨b,hb⟩ := cyclotomic_odd E ρ
  let ε := (cyclotomic E ρ).val
  have hs : star ε = ε := Subtype.ext (cyclotomic_star E ρ)
  refine ⟨1 + (ε - 1) * a, b ^ 2 * a * star a, ?_⟩
  rw [star_add,star_mul',star_sub,star_one,hs]
  change _ = ε + 4 * _
  change ε - 1 = 2 * b at hb
  linear_combination (ε - 1) * ha + (ε - 1 + 2 * b) * a * star a * hb

/-- Normalize by a single global scalar and retain both exact correction formulas. -/
theorem normalize (R : RawTate E E ρ) :
    ∃ (r : Eˣ) (T : Tate E ρ), T.u = principalIdele r * R.u ∧
      T.t = r.val * star r.val * R.t := by
  obtain ⟨w,z,hz⟩ := dyadic E ρ
  obtain ⟨r,b,hr,hb⟩ := approximate_idele R.u w
  let v := w + 4*b
  let y := z + w * star b + b * star w + 4 * b * star b
  have hy : v * star v = (cyclotomic E ρ).val + 4 * y := by
    dsimp only [v,y]
    rw [star_add,star_mul',star_ofNat]
    linear_combination hz
  let a := Units.mk0 r hr
  let u := principalIdele a * R.u
  have hn : u.val * star u.val = (cyclotomic E ρ).val.val *
      algebraMap E (𝔸f E) (r * star r * R.t) := by
    have H := R.norm
    change adeleMap (RingHom.id E) R.u.val * star (adeleMap (RingHom.id E) R.u.val) = _ at H
    rw [adeleMap_id] at H
    change (algebraMap E (𝔸f E) r * R.u.val) * star (algebraMap E (𝔸f E) r * R.u.val) = _
    rw [star_mul',star_algebraMap_finAdele,map_mul,map_mul]
    linear_combination algebraMap E (𝔸f E) r * algebraMap E (𝔸f E) (star r) * H
  have hm : (cyclotomic E ρ).val.val * algebraMap E (𝔸f E) (r * star r * R.t) =
      (cyclotomic E ρ).val.val + 4 * y.val := by
    have hu : u.val = v.val := hb
    rw [← hn,hu]
    exact congrArg (fun x : Ô E => x.val) hy
  obtain ⟨e,he⟩ := RawTate.congruence (ε := cyclotomic E ρ) y.property hm
  exact ⟨a,⟨_,u,hn,R.positive_rescale hr,e,he⟩,rfl,rfl⟩

/-- The normalization preserves the distinguished CM endomorphism modulo two. -/
theorem characteristic_congruence (T : Tate E ρ) (cert : UnitCertificate E) :
    letI := T.weil cert
    (2 : 𝓞 E) ∣ (show 𝓞 E from traceOneStarInt (Fibre E ρ)) - traceOneStarInt E := by
  let := T.weil cert
  let q : 𝓞 E := 2 * ⟨_,W.isIntegral_traceOne⟩ - 1
  have hq : (q : E) = - W.j⁻¹ := by
    change 2 * ((1 - W.j⁻¹)/2) - 1 = _
    ring
  refine ⟨star (T.d * q), ?_⟩
  apply RingOfIntegers.coe_injective
  let tr' : E := WeilData.traceOne (E := Fibre E ρ)
  have diff : tr' - (WeilData.traceOne : E) = 2 * ((T.d : E) * (q : E)) := by
    change (1 - (W.j / T.t)⁻¹) / 2 - (1 - W.j⁻¹) / 2 = _
    rw [hq,inv_div,div_eq_mul_inv T.t]
    linear_combination (norm := ring) - W.j⁻¹ * T.congruent / 2
  change star tr' - star (WeilData.traceOne : E) = 2 * star ((T.d : E) * (q : E))
  rw [← star_sub,diff,star_mul',star_ofNat]

end Colmez.Vacuum.IdealPeriods
