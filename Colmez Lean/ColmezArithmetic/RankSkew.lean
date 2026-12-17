import New.Spanning.Unfolding.Setup
import Lib.Weil.Construction.WeilData

/-!
# Canonical skew element for the marked normalization

Set ϖ = −ȷ⁻¹ and δ = ϖ/(α ᾱ). The self-duality valuation makes δ
a local generator of the different. With this choice the defect is
exactly α ᾱ, so inverse-integrality follows from that of α.
-/
noncomputable section
open New NumberField Valued
open scoped Classical
namespace Colmez.RankFilling

variable (E : Type) [Field E] [CMType E] [WeilData E]

def skewElement : Eˣ := -(Units.mk0 (WeilData.j : E) WeilData.j_ne_zero)⁻¹

theorem star_skew : star (skewElement E).val = -(skewElement E).val := by
  change star (-(WeilData.j : E)⁻¹) = -(-(WeilData.j : E)⁻¹)
  rw [star_neg, star_inv₀, WeilData.star_j, inv_neg]

def alphaNorm : (𝔸f E)ˣ := (WeilData.α : (𝔸f E)ˣ) * star WeilData.α

def localDifferent : (𝔸f E)ˣ := principalIdele (skewElement E) / alphaNorm E

theorem star_localDifferent : star (localDifferent E) = -localDifferent E := by
  have hs : star (principalIdele (skewElement E)) = -principalIdele (skewElement E) :=
    Units.ext (by
      change star (algebraMap E (𝔸f E) (skewElement E).val) = -algebraMap E (𝔸f E) _
      rw [star_algebraMap_finAdele, star_skew, map_neg])
  have hn : star (alphaNorm E) = alphaNorm E := by simp [alphaNorm, star_mul]
  rw [localDifferent, div_eq_mul_inv, star_mul, star_inv, hn, hs, mul_neg, mul_comm]

theorem localDifferent_inverse :
    (localDifferent E)⁻¹.val = -(algebraMap E (𝔸f E) WeilData.j *
      (WeilData.α : (𝔸f E)ˣ).val * star (WeilData.α : (𝔸f E)ˣ).val) := by
  rw [localDifferent, inv_div, div_eq_mul_inv, ← map_inv]
  simp [alphaNorm, skewElement, principalIdele, mul_assoc, mul_left_comm, mul_comm]

theorem localDifferent_v (w : FinPlace E) :
    v ((localDifferent E).val w) =
      WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) := by
  have hi : ((localDifferent E)⁻¹.val w)⁻¹ = (localDifferent E).val w :=
    (eq_inv_of_mul_eq_one_left
      (congrArg (fun x : 𝔸f E ↦ x w) (localDifferent E).mul_inv)).symm
  rw [← hi, localDifferent_inverse, map_inv₀, finAdele_neg_apply, Valuation.map_neg,
    WeilData.self_dual, WithZero.exp_neg]

def skew : SkewDefectDatum E where
  skew := skewElement E
  star_skew := star_skew E
  diffIdele := localDifferent E
  star_diffIdele := star_localDifferent E
  v_diffIdele := localDifferent_v E

theorem defect : (skew E).defectIdele = alphaNorm E := by
  change principalIdele (skewElement E) * (principalIdele (skewElement E) / alphaNorm E)⁻¹ = _
  rw [inv_div, div_eq_mul_inv, mul_comm, mul_assoc, inv_mul_cancel, mul_one]

theorem defect_inv_integral (h : (WeilData.α (E := E))⁻¹.val ∈ Ô E) :
    (skew E).defectIdele⁻¹.val ∈ Ô E := by
  rw [defect, alphaNorm, mul_inv_rev, ← star_inv, Units.val_mul]
  exact mul_mem (star_mem_Ô h) h

end Colmez.RankFilling
