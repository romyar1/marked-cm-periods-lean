import ColmezArithmetic.SeesawOddRows

/-!
# Linearity in the definite rows and the middle string coefficient
-/
noncomputable section
open New New.Space New.Grading NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I X : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I] [DecidableEq X]
    {ε : I → ℤˣ} {V : Space E I ε} {N : E} {n : ℕ}
    (Y : Grading V N X n) (u : unitary (𝔸f E)) (x y : X → 𝔸f E) (c d z : 𝔸f E)

theorem gradeColumn_add :
    gradeColumn Y u (x+y) (c+d) = gradeColumn Y u x c + gradeColumn Y u y d := by
  unfold gradeColumn
  rw [← Matrix.mulVec_add]
  apply congrArg (V.xFin⁻¹.val.mulVec)
  funext i
  obtain ⟨k|k,rfl⟩ := Y.indexEquiv.surjective i <;> simp [mul_add,ite_add_ite]

theorem gradeColumn_smul :
    gradeColumn Y u (z • x) (z*c) = z • gradeColumn Y u x c := by
  unfold gradeColumn
  rw [← Matrix.mulVec_smul]
  apply congrArg (V.xFin⁻¹.val.mulVec)
  funext i
  obtain ⟨k|k,rfl⟩ := Y.indexEquiv.surjective i <;> simp [mul_left_comm,mul_ite]

@[simp] theorem gradeColumn_zero : gradeColumn Y u 0 0 = 0 := by
  simpa using gradeColumn_smul Y u 0 0 0

end Colmez.Seesaw
