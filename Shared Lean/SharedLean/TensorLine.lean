import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sections of free lines

The tensor product of two framed lines has the product coordinate.
The index of a section is computed by passing to the quotient by its
coordinate in the base ring. The result applies to arbitrary sections.
-/
noncomputable section
open scoped TensorProduct
namespace SharedLean.TensorLine

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] R) (d : N ≃ₗ[R] R)

def product : (M ⊗[R] N) ≃ₗ[R] R :=
  (TensorProduct.congr e d).trans (TensorProduct.lid R R)

theorem product_tmul (x : M) (y : N) : product e d (x ⊗ₜ[R] y) = e x * d y := by
  rw [product, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    smul_eq_mul]

/-- Quotient by the span of a section of a framed line. -/
def sectionQuotient (v : M) :
    (M ⧸ Submodule.span R {v}) ≃ₗ[R] (R ⧸ Submodule.span R {e v}) :=
  Submodule.Quotient.equiv _ _ e (by rw [Submodule.map_span, Set.image_singleton]; rfl)

theorem index_eq (v : M) : Nat.card (M ⧸ Submodule.span R {v}) =
    Nat.card (R ⧸ Submodule.span R {e v}) :=
  Nat.card_congr (sectionQuotient e v).toEquiv

end SharedLean.TensorLine
