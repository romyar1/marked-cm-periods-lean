import ColmezArithmetic.SeesawFlipScale
import ColmezArithmetic.SeesawColumnLinear

/-!
# The rational column in each odd string

There is only one extra entry, at the center of the string. Both
changes of basis in the flipped sum separate by blocks. The inverse
formula adapts Axiom Math, New/UpperBound/Seesaw/AdmissibleEvaluation.lean,
revision c578e9b1, Apache 2.0.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J X Y : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    {ε : I → ℤˣ} {η : J → ℤˣ} {V : Space E I ε} {W : Space E J η}
    {N : E} {n : ℕ} (B : Grading V N X n)

def rawColumn (x : X → E) (c : E) : I → E :=
  (x ⊕ᵥ fun b : Fin n ↦ if 2*b.val+1 = n then c else 0) ∘ B.indexEquiv.symm

omit [Fintype X] in
theorem rawColumn_scaled (x : X → E) (c : E) (d : 𝔸f E)
    (u : unitary (𝔸f E)) (y : X → 𝔸f E) (z : 𝔸f E)
    (hx : ∀ i, d * algebraMap E (𝔸f E) (x i) = y i)
    (hc : d * algebraMap E (𝔸f E) c = u.val * z) :
    d • (V.xFin⁻¹.val *ᵥ fun i ↦ algebraMap E (𝔸f E) (rawColumn B x c i)) =
      gradeColumn B u y z := by
  rw [gradeColumn,← Matrix.mulVec_smul]
  apply congrArg (V.xFin⁻¹.val.mulVec)
  funext i
  obtain ⟨k|k,rfl⟩ := B.indexEquiv.surjective i
  · simp [rawColumn,hx]
  · simp [rawColumn,apply_ite (algebraMap E (𝔸f E)),mul_ite,hc]

variable [WeilData E]

theorem flip_inv_point (V : Space E I ε) (W : Space E J η) :
    (flipSum V W).xFin⁻¹.val =
      fromBlocks ((flipFactor E)⁻¹.val • V.xFin⁻¹.val) 0 0 W.xFin⁻¹.val := by
  simp [flipFactor,xFin,Space.sum,flipSpace,← map_inv,← smul_eq_mul_diagonal,← Matrix.ext_iff]

theorem flip_std_point (E X Y : Type) [Field E] [CMType E] [WeilData E]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    (flipSum (stdSpace E X) (stdSpace E Y)).xFin.val =
      diagonal ((fun _ : X ↦ (flipFactor E).val) ⊕ᵥ (1 : Y → 𝔸f E)) := by
  simp [flipFactor,xFin,Space.sum,flipSpace,← Matrix.ext_iff,diagonal_apply,Matrix.one_apply,apply_ite Prod.snd]

end Colmez.Seesaw
