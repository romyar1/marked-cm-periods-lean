import ColmezArithmetic.SeparationVacuumPhases
import Lib.ClassField.Global.CMSplittingCharacters

/-!
# Weil data in the conjugate type from a Tate multiplier

The unit certificate descends through the permutation of archimedean
places. The proof that the multiplier is real follows Axiom Math,
revision c578e9b1, `TateReciprocityWeilData.lean`. No comparison of
algebraic theta sections is used in the construction of the datum.
-/

noncomputable section
open New New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum
variable (E : Type) [Field E] [CMType E] (σ : ℂ ≃+* ℂ)

abbrev Fibre := WithPlaceEmbedding E (CMType.conjBy (E := E) σ).toPlaceEmbedding

def places : InfinitePlace E ≃ InfinitePlace (Fibre E σ) := placeEquivOfRingEquiv E σ

theorem places_apply (w : InfinitePlace E) (z : E) :
    Φ (places E σ w) z = σ (Φ w z) :=
  (CMType.conjBy_Phi σ w z).symm

def UnitCertificate : Prop := ∀ y : E, IsOfFinOrder y →
  ∃ δ : (𝓞 E)ˣ, ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ

theorem unit_conjugate (h : UnitCertificate E) : UnitCertificate (Fibre E σ) := by
  intro y hy
  obtain ⟨δ,hδ,he⟩ := h y hy
  refine ⟨δ, ?_, he⟩
  rw [← Equiv.prod_comp (places E σ)]
  change ∏ w : InfinitePlace E, Φ (places E σ w) (δ : E) = 1
  simp only [places_apply, ← map_prod, hδ, map_one]

theorem splitting [W : WeilData E] (h : UnitCertificate E) :
    Nonempty (SplittingChar (Fibre E σ)) := by
  let : StablyUnramified (Fibre E σ) := W.toStablyUnramified
  exact nonempty_splittingChar (unit_conjugate E σ h)

theorem cyclotomic_star : star (cyclotomic E σ).val.val = (cyclotomic E σ).val.val := by
  refine eq_of_forall_ψf_mul_eq fun z => Subtype.ext ?_
  rw [← ψf_star (z * _), star_mul, star_star, ← map_additive, ψf_star,
    map_additive, mul_comm]

theorem unit_val (u : (Ô E)ˣ) (w : FinPlace E) : Valued.v (u.val.val w) = 1 := by
  have h1 := mem_Ô.mp u.val.property w
  have h2 := mem_Ô.mp u⁻¹.val.property w
  have he : u.val.val * u⁻¹.val.val = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have hm : Valued.v (u.val.val w) * Valued.v (u⁻¹.val.val w) = 1 := by
    rw [← map_mul]
    change Valued.v ((u.val.val * u⁻¹.val.val) w) = 1
    rw [he]
    exact map_one _
  refine le_antisymm h1 ?_
  exact hm.ge.trans ((mul_le_mul_of_nonneg_left h2 zero_le).trans_eq (mul_one _))

variable [W : WeilData E]

/-- A finite transport with the polarized multiplier, congruence
and sign at infinity specified on the original field. -/
structure Tate where
  t : E
  u : (𝔸f E)ˣ
  norm : u.val * star u.val = (cyclotomic E σ).val.val * algebraMap E (𝔸f E) t
  positive : ∀ w : InfinitePlace E, 0 < (σ (Φ w (W.j / t))).im
  d : 𝓞 E
  congruent : t - 1 = 4 * (d : E)

namespace Tate
variable {E σ} (T : Tate E σ)

theorem ne : T.t ≠ 0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  intro h
  simpa [h] using T.positive w

theorem real : star T.t = T.t := by
  have h : star ((cyclotomic E σ).val.val * algebraMap E (𝔸f E) T.t) =
      (cyclotomic E σ).val.val * algebraMap E (𝔸f E) T.t := by
    rw [← T.norm, star_mul, star_star]
  rw [star_mul', cyclotomic_star, star_algebraMap_finAdele] at h
  have hu : IsUnit (cyclotomic E σ).val.val :=
    (cyclotomic E σ).isUnit.map (Ô E).subtype
  exact (algebraMap E (𝔸f E)).injective (hu.mul_right_inj.mp h)

theorem trace_integral : IsIntegral ℤ ((1 - (W.j / T.t)⁻¹) / 2) := by
  have h₂ : IsIntegral ℤ (2 : E) := by
    rw [show (2 : E) = 1+1 by norm_num]
    exact isIntegral_one.add isIntegral_one
  have ht : IsIntegral ℤ T.t := by
    rw [show T.t = 1 + 2 * 2 * (T.d : E) by linear_combination T.congruent]
    exact isIntegral_one.add ((h₂.mul h₂).mul T.d.property)
  have he : (1 - (W.j / T.t)⁻¹) / 2 = T.t * ((1-W.j⁻¹)/2) - 2 * (T.d : E) := by
    rw [inv_div, div_eq_mul_inv T.t]
    linear_combination - T.congruent / 2
  rw [he]
  exact (ht.mul W.isIntegral_traceOne).sub (h₂.mul T.d.property)

theorem pairing :
    algebraMap E (𝔸f E) (W.j / T.t) * (T.u * W.α).val * star (T.u * W.α).val =
      (cyclotomic E σ).val.val * (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
  rw [Units.val_mul, star_mul]
  calc
    _ = algebraMap E (𝔸f E) (W.j / T.t) * (T.u.val * star T.u.val) * W.α.val *
        star W.α.val := by ring
    _ = (cyclotomic E σ).val.val * (algebraMap E (𝔸f E) (W.j / T.t) *
        algebraMap E (𝔸f E) T.t * W.α.val * star W.α.val) := by rw [T.norm]; ring
    _ = _ := by rw [← map_mul, div_mul_cancel₀ _ T.ne]

@[instance_reducible]
def weil (h : UnitCertificate E) : WeilData (Fibre E σ) := by
  letI : StablyUnramified (Fibre E σ) := W.toStablyUnramified
  letI : SplittingChar (Fibre E σ) := (splitting E σ h).some
  refine {
    j := W.j / T.t
    star_j := ?_
    im_pos := ?_
    α := T.u * W.α
    self_dual := ?_
    isIntegral_traceOne := T.trace_integral
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }
  · change star (W.j / T.t) = -(W.j / T.t)
    rw [star_div₀, W.star_j, T.real, neg_div]
  · intro w
    obtain ⟨v,rfl⟩ := (places E σ).surjective w
    exact (places_apply E σ v (W.j / T.t)).symm ▸ T.positive v
  · intro w₀
    let w : FinPlace E := w₀
    change Valued.v ((algebraMap E (𝔸f E) (W.j / T.t) *
      (T.u * W.α).val * star (T.u * W.α).val) w) = _
    rw [T.pairing]
    change Valued.v ((cyclotomic E σ).val.val w *
      (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) w) = _
    rw [map_mul, unit_val, one_mul]
    exact W.self_dual w

end Tate
end Colmez.Vacuum
