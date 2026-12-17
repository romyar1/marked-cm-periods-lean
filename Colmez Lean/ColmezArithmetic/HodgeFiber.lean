import ColmezArithmetic.ResidueAction
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A Hodge subspace in a rank-one de Rham fibre

In a trivialization of de Rham cohomology the ambient space is the
scalar extension of the ring of integers. Its cyclic generator is
the unit tensor. The Hodge subspace need only embed equivariantly.
-/
noncomputable section
open NumberField SharedLean.CM Module
open scoped Classical TensorProduct
namespace Colmez
variable (E : Type) [Field E] [NumberField E]
section
variable (k : Type) [CommRing k]

abbrev DeRhamFiber := k ⊗[ℤ] (𝓞 E)

def deRhamAction : 𝓞 E →+* End k (DeRhamFiber E k) :=
  (Algebra.lsmul k k (DeRhamFiber E k) (A := DeRhamFiber E k)).toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

omit [NumberField E] in
theorem deRhamAction_one (a : 𝓞 E) : deRhamAction E k a 1 = 1 ⊗ₜ[ℤ] a := by
  change ((1 : k) ⊗ₜ[ℤ] a) * (1 : DeRhamFiber E k) = _
  rw [mul_one]

end
variable (k : Type) [Field k]

omit [NumberField E] in
theorem deRham_cyclic : CyclicAction (deRhamAction E k) := by
  refine ⟨1,eq_top_iff.mpr ?_⟩
  intro v hv
  clear hv
  induction v using TensorProduct.inductionOn with
  | tmul c a =>
    have he : c ⊗ₜ[ℤ] a = c • deRhamAction E k a 1 := by
      rw [deRhamAction_one, TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  | add _ _ h h' => exact Submodule.add_mem _ h h'

variable {E k} {V : Type} [AddCommGroup V] [Module k V] (ρ : 𝓞 E →+* End k V)

def HodgeInclusion : Prop :=
  ∃ f : Dual k V →ₗ[k] DeRhamFiber E k, Function.Injective f ∧
    ∀ (a : 𝓞 E) (ξ : Dual k V), f (ξ ∘ₗ ρ a) = deRhamAction E k a (f ξ)

theorem HodgeInclusion.cyclic [FiniteDimensional k V] (h : HodgeInclusion ρ)
    {n : ℕ} (hn : n ≠ 0) (hk : (n : k) = 0) :
    CyclicAction (transposeAction ρ) := by
  obtain ⟨f,hf,he⟩ := h
  exact cyclic_invariant_subspace hn hk (deRham_cyclic E k) f hf he

end Colmez
