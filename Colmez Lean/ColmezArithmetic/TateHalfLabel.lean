import ColmezArithmetic.SeparationDivisionPoint
import New.Derivatives.Vacuum.MarkedCMConjugation

/-!
# The finite label of a marked division generator

The rational point is a lift of the negative address divided by 4N.
The congruence in the chosen approximation is exactly what makes the
label independent of the lift after this division.
-/
noncomputable section
open New New.Variety NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {E : Type} [Field E] [CMType E] {N : ℕ}

def halfLabel (E : Type) [Field E] [NumberField E] (N : ℕ) : Unit → 𝔸f E :=
  ((↑(4*N : ℕ) : E)⁻¹) • (-divisionAddress E N)

def halfLift (N : ℕ) (u : Unit → E) : Unit → E := ((↑(4*N : ℕ) : E)⁻¹) • (-u)

variable [W : WeilData E]

theorem real_halfLift (u : Unit → E) : realImage (halfLift N u) = halfPoint N u := by
  funext i
  simp only [halfLift,halfPoint,realImage_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,
    map_natCast,mul_div_assoc]

theorem finite_halfLift (hN : N ≠ 0) {u : Unit → E}
    (hu : Approximates (divisionAddress E N) N u) :
    torsionClass (finiteImage (halfLift N u)) = torsionClass (halfLabel E N) := by
  obtain ⟨y,hy,he⟩ := hu
  have hm : (↑(4*N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) hN)
  rw [halfLift,map_smul,map_neg,he,neg_add,smul_add,smul_neg ((↑(4*N : ℕ) : E)⁻¹)
    ((4*N) • y),← Nat.cast_smul_eq_nsmul E,inv_smul_smul₀ hm]
  rw [map_add,map_neg,torsionClass_eq_zero.mpr hy,neg_zero,add_zero]
  rfl

theorem generator_label (hN : N ≠ 0) :
    torsionClass (finiteImage (halfLift N (divisionGenerator E hN))) =
      torsionClass (halfLabel E N) :=
  finite_halfLift hN (rational_approx (divisionAddress E N) hN).choose_spec

end Colmez.Vacuum
