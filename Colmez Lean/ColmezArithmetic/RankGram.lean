import ColmezArithmetic.BesselMoment
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# From translated Petersson coefficients to the Gram moment

Use the true adjoint to construct the column vectors in the moment
estimate. Parseval turns a bound on the scalar matrix entries into
the vector inequality. This leaves only the translated matrix
estimate and the unfolding identity as analytic inputs.
-/

noncomputable section
open Module
open scoped InnerProductSpace

namespace Colmez.RankBessel

variable {V X H : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {b : ℝ}

/-- Mixed coefficient estimates for the normalized Poincaré operator. -/
structure MixedGram (A : X →ₗ[ℂ] H) (b : ℝ) where
  I : Type
  [indices : Fintype I]
  basis : OrthonormalBasis I ℂ X
  G : Type
  subgroup : Finset G
  neighborhood : Finset G
  inhabited : subgroup.Nonempty
  subset : subgroup ⊆ neighborhood
  R : G → Module.End ℂ H
  r : G → Module.End ℂ X
  unitary : ∀ g ∈ subgroup, ∃ u : X ≃ₗᵢ[ℂ] X, ∀ x, r g x = u x
  estimate : ∑ g ∈ neighborhood, ∑ i, ∑ j,
    ‖⟪A (basis j), R g (A (basis i))⟫_ℂ - ⟪basis j, r g (basis i)⟫_ℂ‖ ^ 2 ≤
      subgroup.card * (b⁻¹ ^ 12 * finrank ℂ X)

attribute [local instance] MixedGram.indices

variable [FiniteDimensional ℂ H] {A : X →ₗ[ℂ] H} (w : MixedGram A b)

def MixedGram.moment (P : V →ₗ[ℂ] H) (T : V ≃ₗ[ℂ] X) {c : ℂ} (hc : c ≠ 0)
    (he : ∀ v y, ⟪y, P v⟫_ℂ = c * ⟪y, A (T v)⟫_ℂ) : Moment P b where
  X := X
  I := w.I
  basis := w.basis
  T := T
  A := A
  scale := c
  nonzero := hc
  unfolding := he
  G := w.G
  subgroup := w.subgroup
  neighborhood := w.neighborhood
  inhabited := w.inhabited
  subset := w.subset
  R := w.R
  r := w.r
  unitary := w.unitary
  Q g i := A.adjoint (w.R g (A (w.basis i)))
  coefficients g i j := LinearMap.adjoint_inner_right A (w.basis j) _
  estimate := by
    rw [T.finrank_eq]
    refine le_trans (le_of_eq ?_) w.estimate
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← w.basis.sum_sq_norm_inner_right]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sub_right, LinearMap.adjoint_inner_right]

end Colmez.RankBessel
