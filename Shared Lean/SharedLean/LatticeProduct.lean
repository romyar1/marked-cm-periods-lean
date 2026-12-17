import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Direct products of discrete full lattices
-/
namespace SharedLean
variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (L : Submodule ℤ V) (M : Submodule ℤ W) [DiscreteTopology L] [DiscreteTopology M]

theorem discrete_lattice_product : DiscreteTopology (L.prod M) :=
  (Homeomorph.Set.prod (L : Set V) (M : Set W)).discreteTopology_iff.2 inferInstance

theorem full_lattice_product (K : Type*) [NormedField K] [NormedSpace K V] [NormedSpace K W]
    [IsZLattice K L] [IsZLattice K M] :
    letI := discrete_lattice_product L M
    IsZLattice K (L.prod M) := by
  let := discrete_lattice_product L M
  constructor
  change Submodule.span K ((L : Set V) ×ˢ (M : Set W)) = ⊤
  rw [Submodule.span_prod_eq K (show 0 ∈ (L : Set V) from L.zero_mem)
    (show 0 ∈ (M : Set W) from M.zero_mem), IsZLattice.span_top, IsZLattice.span_top]
  exact Submodule.prod_top

end SharedLean
