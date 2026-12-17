import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Scalar extension of a chart comparison in reordered coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open Matrix
open scoped Matrix

variable {I T L K : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Field L] [Field K] (φ : L →+* K) (E : (I → L) ≃ₗ[L] (T → L))

def transportMatrix : Matrix T I K := (LinearMap.toMatrix' E.toLinearMap).map φ

omit [Fintype T] [DecidableEq T] in
theorem transport_apply (v : I → L) :
    transportMatrix φ E *ᵥ (φ ∘ v) = φ ∘ E v := by
  funext i
  rw [transportMatrix,← RingHom.map_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

theorem transport_inverse : transportMatrix φ E * transportMatrix φ E.symm = 1 := by
  unfold transportMatrix
  rw [← Matrix.map_mul,← LinearMap.toMatrix'_comp]
  have he : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => E.apply_symm_apply v
  rw [he,LinearMap.toMatrix'_id,Matrix.map_one _ (map_zero φ) (map_one φ)]

omit [Fintype T] [DecidableEq T] in
theorem transport_reorder (D : (T → L) ≃ₗ[L] (T → L)) (e : I ≃ T) (v : T → L) :
    transportMatrix φ ((LinearEquiv.funCongrLeft L L e).symm.trans D) *ᵥ (φ ∘ v ∘ e) =
      φ ∘ D v := by
  let A := LinearEquiv.funCongrLeft L L e
  change transportMatrix φ (A.symm.trans D) *ᵥ (φ ∘ A v) = _
  rw [transport_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end Colmez.Local.Good
