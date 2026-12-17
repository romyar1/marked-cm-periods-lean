import ColmezArithmetic.RankRegroup

/-!
# Evaluation of the paired chain with a prescribed final rank

Only the pairs below the terminal rank enter the comparison.
-/
noncomputable section
open New Colmez.Seesaw
open scoped TensorProduct
namespace Colmez.RankChain
variable {S M : ℕ → Type} [∀ r, AddCommGroup (S r)] [∀ r, Module ℂ (S r)]
    [∀ r, AddCommGroup (M r)] [∀ r, Module ℂ (M r)]
    (b : ∀ r, S r →ₗ[ℂ] M r →ₗ[ℂ] M (r+1))
    (d : ∀ j, S (2*j) ⊗[ℂ] S (2*j+1))
    (L : ∀ j, M (2*j) →ₗ[ℂ] M (2*(j+1)))

def carry (M : ℕ → Type) [∀ r, AddCommGroup (M r)] [∀ r, Module ℂ (M r)]
    {p n : ℕ} (e : 2*p = n) : M (2*p) →ₗ[ℂ] M n := by
  subst n
  exact LinearMap.id

theorem paired_eval {p n : ℕ} (e : 2*p = n)
    (he : ∀ j < p, TensorChain.liftInPairs b j (d j) = L j) (x : M 0) :
    liftBoth b n (regroup (fun _ : Unit => d) e ()) x =
      carry M e (compUpTo (M := fun j => M (2*j)) L p x) := by
  subst n
  rw [liftBoth_apply]
  change TensorChain.lift b x (2*p) (TensorChain.ofPairs d p) =
    compUpTo (M := fun j => M (2*j)) L p x
  rw [TensorChain.lift_ofPairs]
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [compUpTo_succ_apply,compUpTo_succ_apply,he p p.lt_succ_self,
      ih (fun j hj => he j (by omega))]

end Colmez.RankChain
