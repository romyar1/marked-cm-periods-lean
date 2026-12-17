import ColmezArithmetic.RankRallis
import Colmez.RankChain
import Lib.Weil.Seesaw
import Lib.Weil.DualPair.KernelLaws
import New.Determinant.Exchange.RemovingPlanes

/-!
# Adjoint descent from the first node

We follow the opposite-space argument in Axiom Math's
`New.Determinant.Chain.TriangleLifts`, using just a single pair of
characters and the pullback on forms. The two factors of the new
finite datum come from conjugating the kernel and replacing the
polynomial at infinity. This makes no choice of an abstract adjoint.
-/

noncomputable section

open New New.Space New.Exchange New.WeilData NumberField Fintype
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

namespace Colmez.RankChain

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} (S : Space E n s) (T : Space E m t)
    (l : InfinitePlace E → n → ℤ)

/-- Pull a form back to the opposite space. -/
def oppositeForm (y : S.Form (typeKernel l s)) : S.neg.Form (typeKernel l (-s)) := by
  refine ⟨fun g ↦ y.val (G.neg.symm g), ?_⟩
  apply ((isForm_neg_iff_and_integral_neg S S.neg (neg_mem_neg_Gamma_iff S)).1 l _).1
  simp only [MulEquiv.symm_apply_apply]
  exact y.prop

theorem oppositeForm_apply (y : S.Form (typeKernel l s)) (g : G E s) :
    (oppositeForm S l y).val (G.neg g) = y.val g := by simp [oppositeForm]

variable (a : ∀ (j : Type) [Fintype j], AutChar E)

abbrev opposite (j : Type) [Fintype j] : AutChar E := (a j)⁻¹ * upsilonU1 ^ card j

variable {k : Bool → GInf E t → ℂ} {P Q : MvPolynomial (InfinitePlace E × m × n) ℂ}
    (hP : IsEdgeFamily (fun _ : Unit ↦ a) (kernelPair l s) k false P)
    (hQ : IsEdgeFamily (fun _ : Unit ↦ opposite a) (kernelPair l (-s)) k true Q)
    {𝔪 : Modulus E} (Ψ : Matrix m n 𝔪.ResidueRing → ℂ)

include hP hQ in
/-- The first transposed lift can be made adjoint by a single choice
of finite datum independent of both vectors. -/
theorem opposite_adjoint :
    ∃ Ψ' : Matrix m n 𝔪.ResidueRing → ℂ, ∀ (x : T.Form (k false)) (y : S.Form (typeKernel l s)),
      ⟪x, modLift S T a P Ψ (typeKernel l s) (k false) y⟫_ℂ =
        ⟪modTransposedLift S.neg T (opposite a) Q Ψ' (k false) (typeKernel l (-s)) x,
          oppositeForm S l y⟫_ℂ := by
  obtain ⟨c, _, hc⟩ := exists_conj_modKernel_eq_mul_modKernel_neg S T
  obtain ⟨κ, hκ⟩ := hQ.petersson_lift_eq_mul_inner_modTransposedLift (P.map conj)
  let p (X : Matrix m n 𝔪.ResidueRing) := conj (Ψ (𝔪.normNegOne⁻¹ • X))
  refine ⟨c • conj κ • p, fun x y ↦ ?_⟩
  let L := Space.lift (pairThetaKer S.neg T (opposite a n) (opposite a m))
    (modDatum S.neg T 𝔪 p (Fock.polyVector (realSigns E (homSigns (-s) t)) (P.map conj)))
    (star (oppositeForm S l y).val)
  have hneg := (isForm_neg_iff_and_integral_neg S S.neg (neg_mem_neg_Gamma_iff S)).2
  have hconj (g : G E t) :
      conj ((modLift S T a P Ψ (typeKernel l s) (k false) y).val g) = c * L g := by
    have h₁ : (modLift S T a P Ψ (typeKernel l s) (k false) y).val g =
        ∫ h : G E s, modKernel S T (a n) (a m) 𝔪 Ψ P h g * y.val h ∂S.quotMeasure :=
      congrFun ((hP.isArrow_lift S T Ψ ()).coe_formLift y) g
    have h₂ : L g = ∫ h : G E (-s), modKernel S.neg T (opposite a n) (opposite a m)
        𝔪 p (P.map conj) h g * (star (oppositeForm S l y).val) h ∂S.neg.quotMeasure := rfl
    rw [h₁, h₂, hneg]
    simp [← integral_conj, hc, p, opposite, oppositeForm_apply, mul_assoc, integral_const_mul]
  have hreal : T.petersson x.val (star L) =
      κ * ⟪modTransposedLift S.neg T (opposite a) Q p (k false) (typeKernel l (-s)) x,
        oppositeForm S l y⟫_ℂ := hκ () S.neg T 𝔪 p (oppositeForm S l y) x
  calc
    _ = conj c * T.petersson x.val (star L) := by
      rw [← inner_conj_symm, ← conj_petersson, ← map_mul]
      simp [inner_eq_petersson, petersson, hconj, mul_assoc, integral_const_mul]
    _ = ⟪(c * conj κ) • modTransposedLift S.neg T (opposite a) Q p (k false)
        (typeKernel l (-s)) x, oppositeForm S l y⟫_ℂ := by
      rw [hreal, inner_smul_left, map_mul, starRingEnd_self_apply, mul_assoc]
    _ = _ := by simp [modTransposedLift, modDatum, Pi.smul_comp, smul_smul]

include hP hQ in
/-- Once the first lift is injective, the same datum gives injectivity
after composing it with the reverse arrow. -/
theorem exists_injective_descent
    (hu : Set.InjOn (modLift S T a P Ψ (typeKernel l s) (k false))
      (principalForms S 𝔪 (typeKernel l s))) :
    ∃ p : Matrix m n 𝔪.ResidueRing → ℂ,
      Set.InjOn ((modTransposedLift S.neg T (opposite a) Q p (k false) (typeKernel l (-s))).comp
        (modLift S T a P Ψ (typeKernel l s) (k false))) (principalForms S 𝔪 (typeKernel l s)) := by
  obtain ⟨p, hp⟩ := opposite_adjoint S T l a hP hQ Ψ
  exact ⟨p, first_descent _ _ _ (oppositeForm S l) hu hp⟩

end Colmez.RankChain
