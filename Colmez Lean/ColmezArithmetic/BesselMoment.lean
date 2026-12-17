import SharedLean.LinearTrace.Gram
import Colmez.RankBessel

/-!
# The Bessel rank estimate from translated matrix coefficients

The normalized period identity is stated by testing against each
principal form. For the moment we only need the matrix coefficients
in the prescribed basis, and unitarity on the reduced subgroup. The
translated test for a vector in the kernel vanishes identically.
-/

noncomputable section
open Module Finset SharedLean.LinearTrace
open scoped InnerProductSpace
namespace Colmez.RankBessel
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Moment (P : V →ₗ[ℂ] H) (b : ℝ) where
  X : Type
  [group : NormedAddCommGroup X]
  [inner : InnerProductSpace ℂ X]
  [finite : FiniteDimensional ℂ X]
  I : Type
  [indices : Fintype I]
  basis : OrthonormalBasis I ℂ X
  T : V ≃ₗ[ℂ] X
  A : X →ₗ[ℂ] H
  scale : ℂ
  nonzero : scale ≠ 0
  unfolding : ∀ v y, ⟪y, P v⟫_ℂ = scale * ⟪y, A (T v)⟫_ℂ
  G : Type
  subgroup : Finset G
  neighborhood : Finset G
  inhabited : subgroup.Nonempty
  subset : subgroup ⊆ neighborhood
  R : G → Module.End ℂ H
  r : G → Module.End ℂ X
  unitary : ∀ g ∈ subgroup, ∃ u : X ≃ₗᵢ[ℂ] X, ∀ x, r g x = u x
  Q : G → I → X
  coefficients : ∀ g i j, ⟪basis j, Q g i⟫_ℂ = ⟪A (basis j), R g (A (basis i))⟫_ℂ
  estimate : ∑ g ∈ neighborhood, ∑ i, ‖Q g i - r g (basis i)‖ ^ 2 ≤
    subgroup.card * (b⁻¹ ^ 12 * finrank ℂ V)

attribute [local instance] Moment.group Moment.inner Moment.finite Moment.indices

variable {P : V →ₗ[ℂ] H} {b : ℝ} (w : Moment P b)

theorem Moment.pair (g : w.G) (i : w.I) (x : w.X) :
    ⟪x, w.Q g i⟫_ℂ = ⟪w.A x, w.R g (w.A (w.basis i))⟫_ℂ := by
  rw [← w.basis.sum_repr x, map_sum, sum_inner, sum_inner]
  exact sum_congr rfl fun j _ => by rw [map_smul, inner_smul_left, inner_smul_left, w.coefficients]

theorem Moment.identify (v : V) : P v = w.scale • w.A (w.T v) := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_smul_right, w.unfolding]

include w in
theorem Moment.loss :
    (finrank ℂ (LinearMap.ker P) : ℝ) ≤ b⁻¹ ^ 12 * finrank ℂ V := by
  exact bessel_kernel w.A w.T P w.nonzero w.identify
    (kernel_le_gram_moment w.A w.basis w.R w.r w.Q w.pair w.subgroup w.neighborhood
      w.inhabited w.subset w.unitary w.estimate)

end Colmez.RankBessel
