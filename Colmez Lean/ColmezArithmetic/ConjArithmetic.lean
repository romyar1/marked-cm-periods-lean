/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePolarizer.lean, lines 183–228,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjNormalize
import ColmezArithmetic.ConjTrace
import ColmezArithmetic.TateSignedFrame

/-!
# The finite and archimedean corrections to a calibrated period ideal
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}
variable [W : WeilData E]

/-- The finite Weil identity determines the unnormalized idelic quotient. -/
theorem raw_transport (T : IdealPeriods M E η ρ) (j : E)
    (hj : algebraMap E (𝔸f E) j = T.finitePolarizer)
    (pos : ∀ i, 0 < ((@Φ (Fibre E ρ) _ _ i) j).im) :
    ∃ R : RawTate E E ρ, R.u = T.idele * W.α⁻¹ ∧ R.t = W.j / j := by
  let A := algebraMap E (𝔸f E)
  let α := W.α
  let f := T.idele * α⁻¹
  let κ := CMType.tateCyclotomicIdele E ρ
  have j_ne : j ≠ 0 := by
    intro zero
    have hi := pos (Classical.arbitrary (InfinitePlace (Fibre E ρ)))
    erw [zero, map_zero] at hi
    exact lt_irrefl _ hi
  let J := Units.mk0 j j_ne
  let J₀ := Units.mk0 (WeilData.j : E) WeilData.j_ne_zero
  let π := J₀ * J⁻¹
  have hj' : A J.val * f.val * star f.val = κ.val * A J₀.val := by
    change A j * (T.idele.val * α.inv) * star (T.idele.val * α.inv) = _
    rw [hj,star_mul']
    change (κ.val * (A J₀.val * α.val * star α.val) * (T.idele.inv * star T.idele.inv)) *
      (T.idele.val * α.inv) * (star T.idele.val * star α.inv) = _
    calc
      _ = (κ.val * A J₀.val) * (T.idele.inv * T.idele.val) * star (T.idele.inv * T.idele.val) *
          (α.val * α.inv) * star (α.val * α.inv) := by simp only [star_mul']; ring
      _ = _ := by rw [T.idele.inv_val,α.val_inv,star_one]; simp
  have norm : f.val * star f.val = κ.val * A π.val := by
    have h := congrArg ((J.map A.toMonoidHom).inv * ·) hj'
    change (J.map A.toMonoidHom).inv * (A J.val * f.val * star f.val) = _ at h
    rw [← mul_assoc,← mul_assoc, show (J.map A.toMonoidHom).inv * A J.val = 1 from
      (J.map A.toMonoidHom).inv_val, one_mul] at h
    refine h.trans ?_
    change A J.inv * (κ.val * A J₀.val) = κ.val * A (J₀.val * J.inv)
    rw [map_mul]; ring
  refine ⟨⟨f,W.j / j,?_,?_⟩,rfl,rfl⟩
  · change adeleMap (RingHom.id E) f.val * star (adeleMap (RingHom.id E) f.val) = _
    rw [adeleMap_id,← cyclotomic_tate,div_eq_mul_inv]
    exact norm
  · intro i
    rw [div_div_cancel₀ W.j_ne_zero,← places_apply E ρ i]
    exact pos _

/-- All three comparisons use the same correcting global unit of the field. -/
theorem weil_transport (T : IdealPeriods M E η ρ) (j : E)
    (hj : algebraMap E (𝔸f E) j = T.finitePolarizer)
    (pos : ∀ i, 0 < ((@Φ (Fibre E ρ) _ _ i) j).im) (cert : UnitCertificate E) :
    ∃ (c : Eˣ) (V : WeilData (Fibre E ρ)),
      (show (𝔸f E)ˣ from V.α) = principalIdele c⁻¹ * T.idele ∧
      (show E from V.j) = j * star c.val * c.val ∧
      (letI := V
       (2 : 𝓞 E) ∣ (show 𝓞 E from traceOneStarInt (Fibre E ρ)) - traceOneStarInt E) := by
  obtain ⟨R,hu,ht⟩ := T.raw_transport j hj pos
  obtain ⟨r,S,hs,he⟩ := normalize R
  refine ⟨r⁻¹,S.weil cert,?_,?_,characteristic_congruence S cert⟩
  · change S.u * W.α = _
    rw [hs,hu,inv_inv]
    simp [mul_assoc]
  · change W.j / S.t = j * star (r⁻¹.val) * r⁻¹.val
    rw [Units.val_inv_eq_inv_val,he,ht,div_mul_eq_div_div_swap,div_div_cancel₀ W.j_ne_zero,star_inv₀]
    simp only [div_eq_mul_inv,mul_inv]
    ring

end Colmez.Vacuum.IdealPeriods
