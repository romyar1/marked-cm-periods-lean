import Lib.General.LinearAlgebra.TensorChains

/-!
# Bilinearity of an iterated tensor lift

Both the finite tensors and the initial vectors vary. The recursive
definition is linear in the tensor by construction. Induction in the
tensor product proves linearity in the starting vector as well.
-/
noncomputable section
open New LinearMap
open scoped TensorProduct
namespace Colmez.RankChain
variable {S M : ℕ → Type} [∀ r, AddCommGroup (S r)] [∀ r, Module ℂ (S r)]
    [∀ r, AddCommGroup (M r)] [∀ r, Module ℂ (M r)]
    (b : ∀ r, S r →ₗ[ℂ] M r →ₗ[ℂ] M (r+1))

private theorem lift_add (x y : M 0) (r : ℕ) :
    TensorChain.lift b (x+y) r = TensorChain.lift b x r + TensorChain.lift b y r := by
  induction r with
  | zero =>
    exact LinearMap.ext fun c ↦ smul_add (show ℂ from c) x y
  | succ r ih =>
    refine TensorProduct.ext' (M := S r) (N := TensorChain S r) fun u v ↦ ?_
    change b r u (TensorChain.lift b (x+y) r v) =
      b r u (TensorChain.lift b x r v) + b r u (TensorChain.lift b y r v)
    rw [ih, LinearMap.add_apply, map_add]

private theorem lift_smul (c : ℂ) (x : M 0) (r : ℕ) :
    TensorChain.lift b (c • x) r = c • TensorChain.lift b x r := by
  induction r with
  | zero =>
    exact LinearMap.ext fun t ↦ smul_comm (show ℂ from t) c x
  | succ r ih =>
    refine TensorProduct.ext' (M := S r) (N := TensorChain S r) fun u v ↦ ?_
    change b r u (TensorChain.lift b (c • x) r v) = c • b r u (TensorChain.lift b x r v)
    rw [ih, LinearMap.smul_apply, map_smul]

def liftBoth (r : ℕ) : TensorChain S r →ₗ[ℂ] M 0 →ₗ[ℂ] M r :=
  LinearMap.flip {
    toFun x := TensorChain.lift b x r
    map_add' x y := lift_add b x y r
    map_smul' c x := lift_smul b c x r }

theorem liftBoth_apply (r : ℕ) (t : TensorChain S r) (x : M 0) :
    liftBoth b r t x = TensorChain.lift b x r t := rfl

end Colmez.RankChain
