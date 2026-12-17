import ColmezArithmetic.SeparationLiftChain

/-!
# The actual invariant tensor and its iterated integral

A single invariance identity for the tensor suffices for all source
forms. The linear map applied after integration may include branching
and a scalar normalization.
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
    {X V : Type} [Fintype X] [AddCommGroup V] [Module ℂ V] [Module ℚ V]

/-- An arbitrary finite expansion, indexed for instance by external
translations and residues in the gluing sum. -/
def weighted (r : ℕ) (ψ : X → ℂ) (f : X → ∀ i, S i) : TensorChain S r :=
  ∑ t : X, ψ t • TensorChain.pure (f t) r

def Fixed {r : ℕ} (T : TensorChain S r) : Prop :=
  ∀ a : ∀ i, K i, (∀ i ≥ r, a i = 1) →
    TensorChain.map (fun i => (k i).ω ((a i).val,(a (i+1)).val)) r T = T

omit [Module ℚ V] in
theorem joint_of_fixed {r : ℕ} {ψ : X → ℂ} {f : X → ∀ i, S i}
    (h : Fixed k (weighted r ψ f)) (L : (WeylIndex (n r) κ → ℂ) →ₗ[ℂ] V) :
    Joint k r f (fun t => ψ t • L) := by
  intro a ha β
  have he := congrArg (L ∘ₗ β) (h a ha)
  simpa only [weighted, map_sum, map_smul, TensorChain.map_pure, LinearMap.comp_apply,
    LinearMap.smul_apply] using! he

variable [∀ i, IsLevel (K i)]

/-- The genuine iterated integral of one tensor. -/
def integrated {r : ℕ} (T : TensorChain S r) (φ : AlgForm (n 0) κ (e 0)) :
    AlgForm (n r) κ (e r) :=
  TensorChain.lift (fun i => (k i).lift) φ r T

/-- Expansion of the integral at a terminal point into the plain
unweighted class sum after any linear restriction. -/
theorem expand_tensor {r : ℕ} {ψ : X → ℂ} {f : X → ∀ i, S i}
    (h : Fixed k (weighted r ψ f)) (L : (WeylIndex (n r) κ → ℂ) →ₗ[ℂ] V)
    (hfree : ∀ i < r, ∀ z, classAut stdRatPoints (K i) z = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (g : ∀ i, Gf E (n i)) :
    L ((integrated k (weighted r ψ f) φ).val (g r)) =
      ∑ c : ∀ i : Fin r, StdClasses (K i), ∑ t, ψ t • L (path k (f t) φ (points c g) r) := by
  have he := expand k (joint_of_fixed k h L) hfree hφ g
  simpa only [integrated, weighted, map_sum, map_smul, TensorChain.lift_pure, chain,
    Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    LinearMap.smul_apply] using he

end Colmez.LiftSum
