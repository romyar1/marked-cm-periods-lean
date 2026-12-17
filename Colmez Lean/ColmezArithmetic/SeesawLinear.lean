import ColmezArithmetic.SeesawRow

/-!
# Linearity of the unfolded coefficients

The integrability proof adapts the argument in Axiom Math,
`Lib/Weil/Periods/ConstantTerm.lean`, lines 850–873 at revision
c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.

We verify integrability at each step before commuting subtraction
with the quotient integral. This lets a trace-zero source be replaced
by a difference of translates before imposing any support condition.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw MeasureTheory
namespace Colmez.Seesaw

section Step
variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
    {N : E} {s : ℕ} [WeilData E] (Y : Grading V N X s) (Y' : Grading V' N X' (s-1))
    (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))
    {W W' : Y.besselGroup → ℂ}

theorem step_integrable (hW : Y.IsEquivariant W) (h : G E ε') :
    Integrable (fun r : Y.besselGroup ↦ W r * Y.constTermAtStringMap Y' α f r h)
      Y.besselMeasure := by
  refine integrable_of_isCocompact Y.isCocompact_ratBessel (hW.continuous.mul ?_) ?_
  · obtain ⟨m,s₀,U,D,hframe⟩ := Y.exists_splitting_k_eq_inclMatrix Y'.gradeOf_stringReversal
    have he (Ψ : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)) :
        Y.constTerm Y'.gradeOf Ψ w = U.θ (D.zeroTerm (homHeisenbergOp w Ψ)) :=
      constTerm_eq_theta_zeroTerm D hframe Ψ w
    simp only [constTermAtStringMap, he]
    fun_prop
  · intro γ hγ r
    dsimp only
    rw [hW.rat_mul γ hγ.1]
    exact congrArg (W r * ·) (by
      simpa using (constTermAtStringMap_rat_mul (Y := Y) (Y' := Y') (α := α)
        (f := f) ⟨γ.val,hγ⟩ 1 r.val h))

theorem step_sub (hW : Y.IsEquivariant W) (hW' : Y.IsEquivariant W') (h : G E ε') :
    Y.unfoldStep Y' α f (W-W') h = Y.unfoldStep Y' α f W h - Y.unfoldStep Y' α f W' h := by
  simp only [unfoldStep, Pi.sub_apply, sub_mul]
  exact integral_sub (step_integrable Y Y' α f hW h) (step_integrable Y Y' α f hW' h)

end Step

section Row
variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)
    (ξ : ∀ j, GInf E (R.signs j)) (y : ∀ j, Gf E (R.Y j))
    {W W' : (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ}
    (hW : (R.grading 0 (Nat.zero_le _)).IsEquivariant W)
    (hW' : (R.grading 0 (Nat.zero_le _)).IsEquivariant W')

include hW hW' in
theorem row_sub (k : ℕ) (hk : k ≤ R.len) :
    (withSource R (W-W')).unfoldStageOn ξ y k hk =
      (withSource R W).unfoldStageOn ξ y k hk - (withSource R W').unfoldStageOn ξ y k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext γ
    simp only [AnalyticRow.unfoldStageOn, Pi.sub_apply]
    rw [ih (Nat.le_of_succ_le hk)]
    exact step_sub (R.grading k (Nat.le_of_succ_le hk)) (R.grading (k+1) hk)
      (R.char k) (R.movedDatum ξ y k)
      (row_equivariant (withSource R W) ξ y hW k (Nat.le_of_succ_le hk))
      (row_equivariant (withSource R W') ξ y hW' k (Nat.le_of_succ_le hk)) _

include hW hW' in
theorem row_sub_at (k : ℕ) (hk : k+1 ≤ R.len) (g : G E (R.signs (k+1))) :
    (withSource R (W-W')).unfoldStage ξ y k (Nat.le_of_succ_le hk) (R.grading (k+1) hk) g =
      (withSource R W).unfoldStage ξ y k (Nat.le_of_succ_le hk) (R.grading (k+1) hk) g -
      (withSource R W').unfoldStage ξ y k (Nat.le_of_succ_le hk) (R.grading (k+1) hk) g := by
  unfold AnalyticRow.unfoldStage
  rw [row_sub R ξ y hW hW']
  exact step_sub (R.grading k (Nat.le_of_succ_le hk)) (R.grading (k+1) hk)
    (R.char k) (R.movedDatum ξ y k)
    (row_equivariant (withSource R W) ξ y hW k (Nat.le_of_succ_le hk))
    (row_equivariant (withSource R W') ξ y hW' k (Nat.le_of_succ_le hk)) g

end Row
end Colmez.Seesaw
