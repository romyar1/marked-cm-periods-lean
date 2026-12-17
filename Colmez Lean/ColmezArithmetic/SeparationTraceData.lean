import ColmezArithmetic.SeparationTraceIdeal
import ColmezArithmetic.RetractDual
import SharedLean.CM.PeriodInclusion

/-!
# Period-lattice maps used for an induced mark

The product of the two matching entries is the indicated conjugate of one
generator of the local codifferent, independently of the period vectors.
-/
noncomputable section
open NumberField SharedLean.CM ERH.Colmez Matrix
open scoped Classical Matrix
namespace Colmez.TraceColumn
variable {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B] [Algebra E B]
    {m n : ℕ}

structure Pair (τ : Fin n → B →ₐ[ℚ] ℂ) (_σ : Fin m → E →ₐ[ℚ] ℂ) (r : Fin n → Fin m)
    (Λ : Submodule ℤ (Fin n → ℂ)) (Δ : Submodule ℤ (Fin m → ℂ)) (p : ℕ)
    (f : Matrix (Fin m) (Fin n) ℂ) (u : Matrix (Fin n) (Fin m) ℂ) (γ : B) : Prop where
  generator : Generator E p γ
  row : ∀ x ∈ Λ, f *ᵥ x ∈ Δ
  column : ∀ x ∈ Δ, u *ᵥ x ∈ Λ
  rowDual : ∀ y ∈ (hodgePeriodPairing _).dualSubmodule Δ,
    fᴴ *ᵥ y ∈ (hodgePeriodPairing _).dualSubmodule Λ
  columnDual : ∀ y ∈ (hodgePeriodPairing _).dualSubmodule Λ,
    uᴴ *ᵥ y ∈ (hodgePeriodPairing _).dualSubmodule Δ
  row_zero : ∀ i j, r i ≠ j → f j i = 0
  column_zero : ∀ i j, r i ≠ j → u i j = 0
  product : ∀ i, f (r i) i * u i (r i) = τ i γ
  row_surjective : Function.Surjective f.mulVec
  dual_surjective : Function.Surjective uᴴ.mulVec

theorem adjoint_lattice {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    (f : Matrix (Fin m) (Fin n) ℂ) (hf : ∀ x ∈ Λ, f *ᵥ x ∈ Δ) :
    ∀ y ∈ (hodgePeriodPairing _).dualSubmodule Δ, fᴴ *ᵥ y ∈ (hodgePeriodPairing _).dualSubmodule Λ := by
  intro y hy
  have h := PeriodSummand.into_dual (Δ := Λ) (Λ := Δ) (Matrix.toLin' f) hf y hy
  rwa [periodAdjoint,LinearMap.toMatrix'_toLin',toLin'_apply] at h

end Colmez.TraceColumn
