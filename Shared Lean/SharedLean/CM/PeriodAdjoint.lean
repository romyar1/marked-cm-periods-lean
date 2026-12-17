import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic

/-!
# Adjoint maps in period coordinates

These are the ordinary product coordinates of a torus. The coordinate
pairing and the adjoint are independent of any norm on the product.
-/
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace SharedLean.CM
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]

def periodAdjoint (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) : (J → ℂ) →ₗ[ℂ] (I → ℂ) :=
  Matrix.toLin' (LinearMap.toMatrix' f)ᴴ

theorem periodAdjoint_id : periodAdjoint (LinearMap.id (M := I → ℂ) (R := ℂ)) = LinearMap.id := by
  rw [periodAdjoint,LinearMap.toMatrix'_id,conjTranspose_one,toLin'_one]

theorem periodAdjoint_comp (g : (J → ℂ) →ₗ[ℂ] (K → ℂ)) (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) :
    periodAdjoint (g.comp f) = (periodAdjoint f).comp (periodAdjoint g) := by
  rw [periodAdjoint,LinearMap.toMatrix'_comp,conjTranspose_mul,toLin'_mul]
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem star_twice (x : I → ℂ) : star (star x) = x :=
  funext fun i => _root_.star_star (x i)

private theorem diagonal_action (x y : I → ℂ) : diagonal x *ᵥ y = x * y :=
  funext fun i => mulVec_diagonal x y i

theorem periodAdjoint_pair (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (y : J → ℂ) (x : I → ℂ) :
    ∑ i, periodAdjoint f y i * conj (x i) = ∑ j, y j * conj (f x j) := by
  change (periodAdjoint f y) ⬝ᵥ (star x) = y ⬝ᵥ (star (f x))
  rw [periodAdjoint,toLin'_apply,dotProduct_comm,dotProduct_mulVec,vecMul_conjTranspose,
    star_twice x,LinearMap.toMatrix'_mulVec,dotProduct_comm]

theorem periodAdjoint_diagonal (d : I → ℂ) :
    periodAdjoint (Matrix.toLin' (diagonal d)) = Matrix.toLin' (diagonal (star d)) := by
  rw [periodAdjoint,LinearMap.toMatrix'_toLin']
  apply congrArg Matrix.toLin'
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [diagonal_apply_ne _ hij,diagonal_apply_ne _ (Ne.symm hij)]

theorem periodAdjoint_commute (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) {a : I → ℂ} {b : J → ℂ}
    (h : ∀ x, f (star a * x) = star b * f x) (y : J → ℂ) :
    periodAdjoint f (b * y) = a * periodAdjoint f y := by
  have e : f.comp (Matrix.toLin' (diagonal (star a))) =
      (Matrix.toLin' (diagonal (star b))).comp f := by
    apply LinearMap.ext
    intro x
    funext i
    simp only [LinearMap.comp_apply,toLin'_apply,diagonal_action]
    exact congrFun (h x) i
  have g := congrArg periodAdjoint e.symm
  rw [periodAdjoint_comp,periodAdjoint_comp,periodAdjoint_diagonal,periodAdjoint_diagonal,
    star_twice b,star_twice a] at g
  simpa only [LinearMap.comp_apply,toLin'_apply,diagonal_action] using LinearMap.congr_fun g y

end SharedLean.CM
