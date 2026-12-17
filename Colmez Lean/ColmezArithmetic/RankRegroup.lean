import ColmezArithmetic.RankTensorBoth
import Colmez.SeesawPairs

/-!
# Regrouping the ordered pair tensors

The number of rows is stated externally rather than as twice the
number of pairs. The transports for tensors and output forms are
coherent with the bilinear lift and with the seesaw composite.
-/
noncomputable section
open New Colmez.Seesaw
open scoped TensorProduct
namespace Colmez.RankChain

variable {S M : ℕ → Type} [∀ r, AddCommGroup (S r)] [∀ r, Module ℂ (S r)]
    [∀ r, AddCommGroup (M r)] [∀ r, Module ℂ (M r)]
    (b : ∀ r, S r →ₗ[ℂ] M r →ₗ[ℂ] M (r+1))
    {Y : Type} (d : Y → ∀ j, S (2*j) ⊗[ℂ] S (2*j+1))

def regroup {p n : ℕ} (e : 2*p = n) (y : Y) : TensorChain S n :=
  e ▸ TensorChain.ofPairs (d y) p

def pairEnd {p n : ℕ} (e : 2*p = n) (v : M (2*p)) : M n := e ▸ v

theorem regroup_lift {p n : ℕ} (e : 2*p = n) (y : Y) (x : M 0) :
    liftBoth b n (regroup d e y) x =
      pairEnd (M := M) e (chain (V := fun j ↦ M (2*j))
        (fun j t ↦ TensorChain.liftInPairs b j (d t j)) y p x) := by
  subst n
  rw [liftBoth_apply]
  unfold regroup pairEnd
  change TensorChain.lift b x (2*p) (TensorChain.ofPairs (d y) p) = _
  rw [TensorChain.lift_ofPairs]
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [compUpTo_succ_apply, ih]
    rfl

end Colmez.RankChain
