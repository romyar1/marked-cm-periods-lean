import ColmezArithmetic.SeesawMarkedStep

/-!
# From the two marked unfoldings to an integral on the original row order

The three translates in a pair can be incorporated into the two Schwartz
functions before either integral is evaluated. This computation is pointwise
on the full adelic row and does not restrict its support.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField MeasureTheory
open scoped Classical
namespace Colmez.RankFilling

variable {E I J K X Y Z P Q : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ε : I → ℤˣ} {η : J → ℤˣ} {δ : K → ℤˣ} {V : Space E I ε} {U : Space E J η}
    {T : Space E K δ} {N : E} {n m p : ℕ}
    (A : Grading V N X n) (B : Grading U N Y m) (C : Grading T N Z p)
    (f : P ⊕ Unit ≃ X) (g : Q ⊕ Unit ≃ Y)
    (α β : (n : Type) → [Fintype n] → AutChar E)
    (Φ : 𝒮 (V.hom U)) (Ψ : 𝒮 (U.hom T)) (w : A.besselGroup → ℂ)
    (a : G E ε) (b : G E η) (c k : G E δ)

def doubleMean : ℂ :=
  ∫ r : B.besselGroup, ∫ t : A.besselGroup,
    w t * A.constTermAtStringMap B α Φ t r * B.constTermAtStringMap C β Ψ r k
    ∂A.besselMeasure ∂B.besselMeasure

theorem double_step :
    (markedGrade B g).unfoldStep C β (twistedPairWeil β (b, 1) Ψ)
      (fun r ↦ (markedGrade A f).unfoldStep (markedGrade B g) α
        (twistedPairWeil α (a, 1) Φ) (fun u ↦ w (markedBessel A f u)) (r.val * b)) (k*c) =
      doubleMean A B C α β (twistedPairWeil α (a,b) Φ) (twistedPairWeil β (b,c) Ψ) w k := by
  let W : B.besselGroup → ℂ := fun r ↦
    A.unfoldStep B α (twistedPairWeil α (a, 1) Φ) w (r.val * b)
  have hm (r : (markedGrade B g).besselGroup) :
      (markedGrade A f).unfoldStep (markedGrade B g) α
        (twistedPairWeil α (a, 1) Φ) (fun u ↦ w (markedBessel A f u)) (r.val * b) =
      W (markedBessel B g r) := by
    rw [marked_step_left, marked_step_right]
    rfl
  simp only [hm, marked_step_left]
  simp only [W, unfoldStep, doubleMean, ← integral_mul_const, constTermAtStringMap,
    rep_apply_apply, Prod.mk_mul_mk, mul_one]

end Colmez.RankFilling
