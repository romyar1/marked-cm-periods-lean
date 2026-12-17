import New.UpperBound.Seesaw.UnfoldingStages
import ColmezArithmetic.SeesawDoubleStep

/-!
# A single upper covector for a pair of arbitrary graded spaces

On pure tensors only the finite part changes with the finite arguments.
The two constant terms give a double theta integral on the compact groups.
This uses the two general comparison theorems of Axiom Math,
New/UpperBound/Seesaw/UnfoldingStages.lean, revision c578e9b1, Apache 2.0,
and adapts the argument there to arbitrary graded spaces and lift maps.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw New.Exchange New.Fock New.Kernel
open Matrix NumberField MeasureTheory LinearMap
open scoped Classical TensorProduct
namespace Colmez.Seesaw
open RankFilling

variable {E I J K X Y Z T Q : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : K → ℤˣ}
    {V : Space E I ε} {W : Space E J η} {U : Space E K ζ} {N : E} {p q r : ℕ}
    {A : Grading V N X p} {B : Grading W N Y q} {C : Grading U N Z r}
    (D : DoubleLiftData T Q A B C)
    (u : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε η))))
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns η ζ))))

set_option maxHeartbeats 1500000 in
theorem double_zero_integrated :
    ∃ w : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E
      (homSigns (1 : Y → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : T → ℤˣ))))),
      ∀ (F : (V.hom W).finitePart) (H : (W.hom U).finitePart),
        D.splitting.zeroTerm (homHeisenbergOp (stackedStringMap A B C)
          (arrowProduct ((V.hom W).integrated u F.val) ((W.hom U).integrated v H.val))) =
        ((stdSpace E Y).hom (flipSum (stdSpace E X) (stdSpace E T))).integrated w
          (arrowTensor (D.finEval (arrowProduct F.val H.val))) := by
  choose w hw using exists_zeroTerm_rho_integrated_eq D.splitting
  simp only [D.arrowTensor_finEval]
  simp +instances only [arrowProduct, ContinuousLinearMap.comp_apply, CoordChange.map_integrated,
    boxProd_integrated, hw]
  exact ⟨_, fun _ _ ↦ rfl⟩

variable {κ : InfinitePlace E → ℕ → ℕ} {e e' e'' : InfinitePlace E → ℤ}
    {a b : AutChar E}
    {L : ↥((stdSpace E X).hom (stdSpace E Y)).finitePart →ₗ[ℂ]
      ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm Y κ e')}
    {M : ↥((stdSpace E Y).hom (stdSpace E T)).finitePart →ₗ[ℂ]
      ↥(AlgForm Y κ e') →ₗ[ℂ] ↥(AlgForm T κ e'')}

set_option maxHeartbeats 1700000 in
theorem double_coefficient
    (hL : IsThetaLift κ e e' (fun _ : Unit ↦ rankTwist a) (fun _ ↦ L))
    (hM : IsThetaLift κ e' e'' (fun _ : Unit ↦ rankTwist b) (fun _ ↦ M))
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) :
    ∃ t' : (WeylIndex T κ → ℂ) →ₗ[ℂ] ℂ,
      ∀ (F : (V.hom W).finitePart) (H : (W.hom U).finitePart)
        (φ : AlgForm X κ e) (k : G E (1 : Z → ℤˣ)),
        doubleMean A B C (rankTwist a) (rankTwist b)
          ((V.hom W).integrated u F.val) ((W.hom U).integrated v H.val) (A.sourceFn t φ)
          (C.inclX k) =
        algFormCoeff 1 t'
          (TensorProduct.lift (LinearMap.flip
            (compl₁₂ (llcomp ℂ (AlgForm X κ e) (AlgForm Y κ e') (AlgForm T κ e'')) M L))
            (D.finEval (arrowProduct F.val H.val)) φ) (D.embX k) := by
  obtain ⟨z,hz⟩ := D.exists_integral_constTermAtStringMap_mul_eq
  obtain ⟨w,hw⟩ := double_zero_integrated D u v
  obtain ⟨t',ht⟩ := integral_theta_tripleWeil_eq_lift_comp
    (a := fun _ : Unit ↦ a) (b := fun _ : Unit ↦ b) hL hM (z • w) t
  refine ⟨t',fun F H φ k ↦ ?_⟩
  refine .trans ?_ (ht () (D.finEval (arrowProduct F.val H.val)) φ (D.embX k))
  refine (hz a b _ _ k _ (isEquivariant_sourceFn A D.odd_length t φ)).trans ?_
  simp [hw, sourceFn_inclX, integral_const_mul]

end Colmez.Seesaw
