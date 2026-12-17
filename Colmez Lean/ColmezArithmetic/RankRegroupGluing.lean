import ColmezArithmetic.RankRegroupAction

/-!
# Regrouping a sum of matched pure pairs

Each pair has its own finite indexing set. A single global choice
provides the two corresponding arrows in their original order.
-/
noncomputable section
open New New.TensorChain Colmez.Seesaw
open scoped Classical TensorProduct
namespace Colmez.RankChain

variable {S U : ℕ → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    [∀ i, Fintype (U i)] {p n : ℕ}

theorem regroup_gluing (e : 2*p = n) (d : ∀ j, Joint S j)
    (f : ∀ i : Fin p, U i → Joint S i) (v : (∀ i : Fin p, U i) → ∀ r, S r)
    (hd : ∀ i : Fin p, d i = ∑ y, f i y)
    (hv : ∀ t (i : Fin p), v t (2*i.val) ⊗ₜ[ℂ] v t (2*i.val+1) = f i (t i)) :
    regroup (S := S) (fun _ : Unit ↦ d) e () =
      ∑ t : ∀ i : Fin p, U i, TensorChain.pure (v t) n := by
  let g (j : ℕ) (y : U j) : Joint S j := if hj : j < p then f ⟨j,hj⟩ y else 0
  let F (t : ∀ i : Fin p, U i) (j : ℕ) := v t (2*j) ⊗ₜ[ℂ] v t (2*j+1)
  have hf (t : ∀ i : Fin p, U i) (i : Fin p) : F t i = g i (t i) := by
    simpa [g] using hv t i
  rw [regroup_expansion S e (fun _ : Unit ↦ d) g F hf (fun _ ↦ 1) (fun _ _ ↦ 1) ()
    (fun i ↦ by simpa [g] using hd i)]
  simp only [Finset.prod_const_one,one_smul]
  exact Finset.sum_congr rfl fun t _ ↦ regroup_pure F e t (v t) (fun _ _ ↦ rfl)

end Colmez.RankChain
