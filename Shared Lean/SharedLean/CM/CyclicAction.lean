import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Restriction of cyclic dual actions

For a commutative ring acting on a vector space, transpose gives a
second action on the dual. Cyclicity passes to equivariant quotients,
and cyclicity on the dual passes to the dual of an invariant subspace.
-/
noncomputable section
open Module
namespace SharedLean.CM
variable {A k V W : Type*} [CommRing A] [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

def transposeAction (ρ : A →+* End k V) : A →+* End k (Dual k V) where
  toFun a := (ρ a).dualMap
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' a b := by ext; simp
  map_mul' a b := by
    rw [mul_comm a b, map_mul]
    rfl

def CyclicAction (ρ : A →+* End k V) : Prop :=
  ∃ v, Submodule.span k (Set.range fun a => ρ a v) = ⊤

variable {ρ : A →+* End k V} {σ : A →+* End k W}

theorem CyclicAction.image (h : CyclicAction ρ) (f : V →ₗ[k] W) (hf : Function.Surjective f)
    (he : ∀ a v, f (ρ a v) = σ a (f v)) : CyclicAction σ := by
  obtain ⟨v,hv⟩ := h
  have ht := congrArg (Submodule.map f) hv
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf, Submodule.map_span,
    ← Set.range_comp] at ht
  exact ⟨f v,by simpa only [Function.comp_def,he] using ht⟩

theorem CyclicAction.restrictDual (h : CyclicAction (transposeAction σ)) (f : V →ₗ[k] W)
    (hf : Function.Injective f) (he : ∀ a v, f (ρ a v) = σ a (f v)) :
    CyclicAction (transposeAction ρ) := by
  apply h.image f.dualMap (LinearMap.dualMap_surjective_of_injective hf)
  intro a ξ
  ext v
  exact congrArg ξ (he a v).symm

theorem CyclicAction.bidual [FiniteDimensional k V] (h : CyclicAction ρ) :
    CyclicAction (transposeAction (transposeAction ρ)) :=
  h.image (evalEquiv k V).toLinearMap (evalEquiv k V).surjective (fun _ _ => rfl)

end SharedLean.CM
