import SharedLean.CM.ProjectiveDual
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The cotangent comparison dual to a base change of tangent spaces
-/

noncomputable section
namespace Colmez.Local.Good

open Module SharedLean.CM
open scoped Classical Matrix

variable {k l V T : Type} [Field k] [Field l] [Algebra k l]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Fintype T]

/-- Identify the scalar extension of the dual with coordinate
functionals on the local tangent space. The equality is tested
on the original tangent vectors. -/
theorem dual_chart (g : V →ₗ[k] (T → l)) (h : IsBaseChange l g) :
    ∃ f : Dual k V →ₛₗ[algebraMap k l] (T → l),
      Submodule.span l (Set.range f) = ⊤ ∧
      ∀ (ξ : Dual k V) (v : T → l), v = f ξ ↔ ∀ x, v ⬝ᵥ g x = algebraMap k l (ξ x) := by
  let D := dotProductEquiv l T
  let f : Dual k V →ₛₗ[algebraMap k l] (T → l) :=
    { toFun := fun ξ => D.symm (h.toDual ξ)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun r x => by rw [map_smul,← IsScalarTower.algebraMap_smul l r,map_smul] }
  refine ⟨f,eq_top_iff.mpr ?_,fun ξ v => ?_⟩
  · intro v hv
    clear hv
    obtain ⟨z,rfl⟩ := D.symm.surjective v
    let M := Submodule.span l (Set.range f)
    change D.symm z ∈ M
    refine (projective_dual_baseChange h).inductionOn z ?_ ?_ ?_
    · intro ξ
      exact Submodule.subset_span ⟨ξ,rfl⟩
    · intro r a ha
      rw [map_smul]
      exact M.smul_mem _ ha
    · intro a b ha hb
      rw [map_add]
      exact M.add_mem ha hb
  change v = D.symm (h.toDual ξ) ↔ _
  rw [← D.injective.eq_iff,D.apply_symm_apply]
  constructor
  · intro he x
    change D v (g x) = _
    rw [he,h.toDual_comp_apply]
  intro he
  apply h.algHom_ext
  intro x
  rw [h.toDual_comp_apply]
  exact he x

end Colmez.Local.Good
