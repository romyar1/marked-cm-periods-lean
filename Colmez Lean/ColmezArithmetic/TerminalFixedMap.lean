import ColmezArithmetic.SeparationLiftTensor
import ColmezArithmetic.RankRegroupAction

/-!
# Endomorphisms of a jointly invariant tensor

On the far end of an integrated edge one may take the identity at
the terminal level. At intermediate levels both group actions enter.
-/
noncomputable section
open New New.Kernel NumberField Finset
open scoped Classical
namespace Colmez.LiftSum

variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))}
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))

    {X : Type} [Fintype X] {r : ℕ} {ψ : X → ℂ} {f : X → ∀ i, S i}

theorem fixed_map (h : Fixed k (weighted r ψ f)) (A : ∀ i, Module.End ℂ (S i))
    (hA : ∀ i < r, ∀ (a : K i) (b : K (i+1)) (v : S i),
      (k i).ω (a.val,b.val) (A i v) = A i ((k i).ω (a.val,b.val) v)) :
    Fixed k (TensorChain.map A r (weighted r ψ f)) := by
  intro a ha
  refine Eq.trans ?_ (congrArg (TensorChain.map A r) (h a ha))
  simp only [weighted, map_sum, map_smul, TensorChain.map_pure]
  refine sum_congr rfl fun z _ => congrArg (fun u => ψ z • u) ?_
  exact TensorChain.pure_congr fun i hi => hA i hi _ _ _

end Colmez.LiftSum

namespace Colmez.RankChain
open scoped TensorProduct

variable {S : ℕ → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {p n : ℕ} (e : 2*p = n)
    (u : ∀ i, S (2*i) ⊗[ℂ] S (2*i+1)) (A : ∀ i, Module.End ℂ (S i)) (d : ∀ i, S i)

theorem map_to_pure (h : ∀ i < p, TensorProduct.map (A (2*i)) (A (2*i+1)) (u i) =
    d (2*i) ⊗ₜ[ℂ] d (2*i+1)) :
    TensorChain.map A n (regroup (S := S) (fun _ : Unit => u) e ()) = TensorChain.pure d n := by
  subst n
  change TensorChain.map A (2*p) (TensorChain.ofPairs u p) = _
  rw [TensorChain.map_ofPairs]
  exact regroup_pure (S := S)
    (fun _ : Unit => fun i => TensorProduct.map (A (2*i)) (A (2*i+1)) (u i)) rfl () d h

end Colmez.RankChain
