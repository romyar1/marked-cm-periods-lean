import SharedLean.CM.InvertibleLine
import SharedLean.CM.Saturated

/-!
# Specializing a saturated submodule of an invertible line

The inclusion is linear over the base. For any collection of
endomorphisms that act by scalars on the ambient line, the new
inclusion into the finite algebra intertwines the same scalars.
-/
noncomputable section
open Module
namespace SharedLean.CM

variable {R S M H : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    [AddCommGroup H] [Module R H] [Module S H] [IsScalarTower R S H]
    [Module.Invertible S H] [AddCommGroup M] [Module R M]

theorem specialize_saturated_line (P : Ideal R) [P.IsMaximal] (j : M →ₗ[R] H)
    (hj : Function.Injective j) (ht : Module.IsTorsionFree R (H ⧸ LinearMap.range j)) :
    ∃ (f : M →ₗ[R] S) (g : S →ₗ[R] M) (d : R), d ∉ P ∧
      (∀ x, g (f x) = d • x) ∧
      ∀ (a : S) (u : End R M), (∀ x, j (u x) = a • j x) → ∀ x, f (u x) = a * f x := by
  have : Module.Finite R H := Module.Finite.trans (R := R) (A := S) (M := H)
  obtain ⟨r,hr⟩ := saturated_retraction j hj ht
  obtain ⟨f,y,d,hd,he⟩ := invertible_at_base (S := S) (M := H) P
  let g : S →ₗ[R] H := ((LinearMap.id (R := S) (M := S)).smulRight y).restrictScalars R
  refine ⟨f.restrictScalars R ∘ₗ j,r ∘ₗ g,d,hd,?_,?_⟩
  · intro x
    change r (f (j x) • y) = d • x
    rw [he,algebraMap_smul,map_smul,hr]
  · intro a u h x
    change f (j (u x)) = a * f (j x)
    rw [h,map_smul,smul_eq_mul]

end SharedLean.CM
