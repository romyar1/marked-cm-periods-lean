import ColmezArithmetic.SeesawOuterScale
import Lib.Weil.DualPair.TwoEdges

/-!
# The scale of the negated summand

The quotient of the auxiliary generator by its conjugate is already
one at every terminal place. It is also the residual factor when
the Weil idele cancels from the scale of the negated summand.
The scale identities adapt Axiom Math, New/UpperBound/Seesaw/GoodDatum.lean
and AdmissibleEvaluation.lean, revision c578e9b1, Apache 2.0.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw New.WeilData NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] (𝔪 : Modulus E) {S : Finset (FinPlace E)}
    (hoff : ∀ w ∈ S, w ∉ 𝔪.places ∧ star w ∉ 𝔪.places)

local notation "e" => terminalIdem S

include hoff in
theorem generator_terminal : e * 𝔪.generator.val = e := by
  ext w
  by_cases hw : w ∈ (S : Set (FinPlace E)).conjClosure
  · have hn : w ∉ 𝔪.places := by
      rcases hw with hw|hw
      · exact (hoff w hw).1
      · simpa using (hoff (star w) hw).2
    simp [𝔪.generator_apply_of_notMem hn]
  · simp [terminalIdem,hw]

include hoff in
theorem ratio_terminal : e * auxRatio 𝔪 = e := by
  have h := generator_terminal 𝔪 hoff
  have hi : e * 𝔪.generator⁻¹.val = e := by
    calc
      _ = (e * 𝔪.generator.val) * 𝔪.generator⁻¹.val := by rw [h]
      _ = e := by rw [mul_assoc,Units.mul_inv,mul_one]
  have hs : star e = e := by simp [terminalIdem]
  rw [auxRatio,← mul_assoc,h,← hs,← star_mul',hi,hs]

include hoff in
theorem target_eq_ratio : targetScale 𝔪 S = auxRatio 𝔪 := by
  rw [targetScale,sub_mul,one_mul,ratio_terminal 𝔪 hoff,add_sub_cancel]

variable [WeilData E]

def flipFactor (E : Type) [Field E] [CMType E] [WeilData E] : (𝔸f E)ˣ :=
  Units.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).toMonoidHom
    (star (flipIdele normNegOne 1))

theorem flipFactor_value :
    (flipFactor E).val = star (normNegOne (E := E) : 𝔸f E) * ↑(star α * α⁻¹ : (𝔸f E)ˣ) := by
  simp [flipFactor,val_flipIdele,mul_assoc]

theorem flipFactor_ratio :
    (flipFactor E).val * (divStar ((α : (𝔸f E)ˣ) / star 𝔪.generator)).val =
      star (normNegOne (E := E) : 𝔸f E) * auxRatio 𝔪 := by
  have h : star (α : (𝔸f E)ˣ) * α⁻¹ * ((α / star 𝔪.generator) * star (α / star 𝔪.generator)⁻¹) =
      𝔪.generator * star 𝔪.generator⁻¹ := by
    simp [div_eq_mul_inv,star_mul',mul_comm,mul_left_comm]
  rw [flipFactor_value,mul_assoc,coe_divStar,← Units.coe_star,← Units.val_mul,← Units.val_mul,h,
    Units.val_mul,Units.coe_star,auxRatio]

end Colmez.Seesaw
