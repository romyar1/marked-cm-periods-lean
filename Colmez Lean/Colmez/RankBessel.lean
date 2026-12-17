import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# From the second moment to the kernel of the Bessel period (§4)

The estimates below accept the second moment on a neighborhood of the
reduced Bessel subgroup. They prove the restriction to the subgroup, the
cancellation of its order, and the dimension bound after identifying the
Poincaré series with the Bessel map. The analytic second moment itself is
a separate input.
-/

noncomputable section

open scoped InnerProductSpace
open Module Finset

namespace Colmez.RankBessel

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [Fintype I]

/-- Every orthonormal direction in the kernel contributes one unit of
squared Hilbert–Schmidt error. The basis in the hypothesis need not be
adapted to the kernel. -/
theorem kernel_le_gram_error (P : X →ₗ[ℂ] Y) (b : OrthonormalBasis I ℂ X) :
    (finrank ℂ (LinearMap.ker P) : ℝ) ≤
      ∑ i, ‖LinearMap.adjoint P (P (b i)) - b i‖ ^ 2 := by
  let S := LinearMap.ker P
  let e := stdOrthonormalBasis ℂ S
  let v := S.subtypeₗᵢ ∘ e
  have hv : Orthonormal ℂ v := S.subtypeₗᵢ.orthonormal_comp_iff.mpr e.orthonormal
  have hk (j : Fin (finrank ℂ S)) : P (v j) = 0 := (e j).property
  calc
    _ = ∑ j, ∑ i, ‖⟪v j, b i⟫_ℂ‖ ^ 2 := by
      simp_rw [b.sum_sq_norm_inner_left, hv.norm_eq_one]
      simp [S]
    _ = ∑ i, ∑ j, ‖⟪v j, LinearMap.adjoint P (P (b i)) - b i⟫_ℂ‖ ^ 2 := by
      rw [sum_comm]
      simp only [inner_sub_right, LinearMap.adjoint_inner_right, hk, inner_zero_left,
        zero_sub, norm_neg]
    _ ≤ _ := sum_le_sum fun i _ ↦ hv.sum_inner_products_le _

/-- Restrict the nonnegative second moment to the reduced subgroup, where
the test operator is unitary and the Bessel translation identity holds.
The bound on the right is *per group element*. -/
theorem kernel_le_of_second_moment {G : Type*} (P : X →ₗ[ℂ] Y)
    (b : OrthonormalBasis I ℂ X) (R : G → Module.End ℂ Y) (r : G → Module.End ℂ X)
    (S A : Finset G) (hs : S.Nonempty) (hsub : S ⊆ A)
    (hu : ∀ g ∈ S, ∃ u : X ≃ₗᵢ[ℂ] X, ∀ x, r g x = u x)
    (htr : ∀ g ∈ S, ∀ x, LinearMap.adjoint P (R g (P x)) = LinearMap.adjoint P (P (r g x)))
    {B : ℝ} (hm : ∑ g ∈ A, ∑ i, ‖LinearMap.adjoint P (R g (P (b i))) - r g (b i)‖ ^ 2 ≤
      S.card * B) :
    (finrank ℂ (LinearMap.ker P) : ℝ) ≤ B := by
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ _g ∈ S, (finrank ℂ (LinearMap.ker P) : ℝ) := by simp
    _ ≤ ∑ g ∈ S, ∑ i, ‖LinearMap.adjoint P (R g (P (b i))) - r g (b i)‖ ^ 2 := by
      refine sum_le_sum fun g hg ↦ ?_
      obtain ⟨u, hu'⟩ := hu g hg
      simp_rw [htr g hg, hu']
      exact kernel_le_gram_error P (b.map u)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hm

omit [FiniteDimensional ℂ Y] in
/-- Transport the kernel bound through the class evaluation coordinates
and the common normalization of the Poincaré series. -/
theorem bessel_kernel {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : X →ₗ[ℂ] Y) (T : V ≃ₗ[ℂ] X) (B : V →ₗ[ℂ] Y)
    {c : ℂ} (hc : c ≠ 0) (hid : ∀ x, B x = c • P (T x))
    {bound : ℝ} (hbound : (finrank ℂ (LinearMap.ker P) : ℝ) ≤ bound) :
    (finrank ℂ (LinearMap.ker B) : ℝ) ≤ bound := by
  let f : LinearMap.ker B →ₗ[ℂ] LinearMap.ker P :=
    (T.toLinearMap.comp (LinearMap.ker B).subtype).codRestrict _ (by
      intro x
      have hx : B x = 0 := x.property
      rw [hid, smul_eq_zero] at hx
      exact hx.resolve_left hc)
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (T.injective (congrArg Subtype.val h))
  exact (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hinj)).trans hbound

end Colmez.RankBessel
