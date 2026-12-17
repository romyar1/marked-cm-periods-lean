import ColmezArithmetic.RankRegroupSum

/-!
# Regrouping and the level action

A fixed pair at every step gives a fixed tensor on the entire chain.
Regrouping pure pairs recovers the ordered tensor of individual arrows.
-/
noncomputable section
open New New.TensorChain Colmez.Seesaw
open scoped TensorProduct
namespace Colmez.RankChain

variable {S : ℕ → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {p n : ℕ} {U : Type} (d : U → ∀ j, Joint S j) (e : 2*p = n) (u : U)

theorem regroup_congr {V : Type} (d' : V → ∀ j, Joint S j) (v : V)
    (h : ∀ j < p, d u j = d' v j) :
    regroup (S := S) d e u = regroup (S := S) d' e v := by
  subst n
  exact (combinePairs_pure S _ (d u)).symm.trans
    ((congrArg (combinePairs S _) (TensorChain.pure_congr h)).trans (combinePairs_pure S _ (d' v)))

theorem regroup_fixed (t : ∀ i, Module.End ℂ (S i))
    (h : ∀ j < p, TensorProduct.map (t (2*j)) (t (2*j+1)) (d u j) = d u j) :
    TensorChain.map t n (regroup (S := S) d e u) = regroup (S := S) d e u := by
  subst n
  change TensorChain.map t (2*p) (TensorChain.ofPairs (d u) p) = _
  rw [TensorChain.map_ofPairs]
  exact regroup_congr (S := S)
    (fun a j ↦ TensorProduct.map (t (2*j)) (t (2*j+1)) (d a j)) rfl u d u h

theorem regroup_pure (v : ∀ i, S i)
    (h : ∀ j < p, d u j = v (2*j) ⊗ₜ[ℂ] v (2*j+1)) :
    regroup (S := S) d e u = TensorChain.pure v n := by
  subst n
  refine (regroup_congr (S := S) d rfl u (fun _ : Unit ↦ fun j ↦
    v (2*j) ⊗ₜ[ℂ] v (2*j+1)) () h).trans ?_
  exact TensorChain.compUpTo_liftInPairs_tmul (M := fun j ↦ ↥(TensorChain S j))
    (fun j ↦ TensorProduct.mk ℂ (S j) (TensorChain S j)) v p (1 : ℂ)

end Colmez.RankChain
