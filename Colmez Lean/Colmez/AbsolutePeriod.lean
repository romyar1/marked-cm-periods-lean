import SharedLean.CM.Inflation
import Colmez.Criterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Evaluating one functional on the absolute Galois group

Only functions inflated from finite quotients are evaluated. A linear
extension to the ambient function space is immaterial on all such inputs.
-/
noncomputable section
open SharedLean.CM
namespace Colmez

abbrev Qbar := AlgebraicClosure ℚ
abbrev AbsolutePeriod := Functional (Qbar ≃ₐ[ℚ] Qbar)

variable {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [Normal ℚ K]

def pullAlong (j : K →ₐ[ℚ] L) :
    ((K ≃ₐ[ℚ] K) → ℂ) →ₗ[ℂ] ((L ≃ₐ[ℚ] L) → ℂ) where
  toFun f := f ∘ restrictAlong j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def periodOn (P : AbsolutePeriod) (j : K →ₐ[ℚ] Qbar) : Functional (K ≃ₐ[ℚ] K) :=
  P.comp (pullAlong j)

@[simp] theorem periodOn_one (P : AbsolutePeriod) (j : K →ₐ[ℚ] Qbar) :
    periodOn P j 1 = P 1 := rfl

variable [Normal ℚ L]

theorem periodOn_comp (P : AbsolutePeriod) (j : K →ₐ[ℚ] L) (i : L →ₐ[ℚ] Qbar)
    (f : (K ≃ₐ[ℚ] K) → ℂ) :
    periodOn P i (pullAlong j f) = periodOn P (i.comp j) f := by
  apply congrArg P
  funext g
  exact congrArg f (restrictAlong_comp j i g)

end Colmez
