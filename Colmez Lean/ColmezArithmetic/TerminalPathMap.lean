import ColmezArithmetic.SeparationLiftChain

/-!
# Multilinearity on a fixed tuple of classes

Once the representatives are fixed, evaluation on any tuple of
Schrödinger functions is linear on the full tensor product.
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

def pathMap (φ : AlgForm (n 0) κ (e 0)) (g : ∀ i, Gf E (n i)) (r : ℕ) :
    TensorChain S r →ₗ[ℂ] (WeylIndex (n r) κ → ℂ) :=
  TensorChain.lift (M := fun i => WeylIndex (n i) κ → ℂ)
    (fun i => (k i).jetMap ∘ₗ (k i).ω (g i, g (i+1))) (φ.val (g 0)) r

theorem pathMap_pure (φ : AlgForm (n 0) κ (e 0)) (g : ∀ i, Gf E (n i)) (r : ℕ)
    (u : ∀ i, S i) : pathMap k φ g r (TensorChain.pure u r) = path k u φ g r := by
  rw [pathMap, TensorChain.lift_pure]
  rfl

end Colmez.LiftSum
