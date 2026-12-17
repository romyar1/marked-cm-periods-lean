import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rank loss from the squared error of translated Gram matrices

The source is finite dimensional. No finiteness or completeness is
required of the space containing its image. Each translated matrix
has range perpendicular to the kernel, so a unitary comparison costs
at least one squared unit per missing dimension.
-/
noncomputable section
namespace SharedLean.LinearTrace
open Module Finset
open scoped InnerProductSpace

variable {X Y I G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [Fintype I]

theorem codimension_le_error (K : Submodule ℂ X) (b : OrthonormalBasis I ℂ X)
    (q : I → X) (h : ∀ x ∈ K, ∀ i, ⟪x, q i⟫_ℂ = 0) :
    (finrank ℂ K : ℝ) ≤ ∑ i, ‖q i - b i‖ ^ 2 := by
  let e := stdOrthonormalBasis ℂ K
  let v := K.subtypeₗᵢ ∘ e
  have hv : Orthonormal ℂ v := K.subtypeₗᵢ.orthonormal_comp_iff.mpr e.orthonormal
  have hk (j : Fin (finrank ℂ K)) (i : I) : ⟪v j, q i⟫_ℂ = 0 := h _ (e j).property i
  calc
    _ = ∑ j, ∑ i, ‖⟪v j, b i⟫_ℂ‖ ^ 2 := by
      simp_rw [b.sum_sq_norm_inner_left, hv.norm_eq_one]
      simp
    _ = ∑ i, ∑ j, ‖⟪v j, q i - b i⟫_ℂ‖ ^ 2 := by
      rw [sum_comm]
      simp only [inner_sub_right, hk, zero_sub, norm_neg]
    _ ≤ _ := sum_le_sum fun i _ => hv.sum_inner_products_le _

variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem kernel_le_gram_moment (A : X →ₗ[ℂ] Y) (b : OrthonormalBasis I ℂ X)
    (R : G → Module.End ℂ Y) (r : G → Module.End ℂ X)
    (Q : G → I → X) (hq : ∀ g i x, ⟪x, Q g i⟫_ℂ = ⟪A x, R g (A (b i))⟫_ℂ)
    (S T : Finset G) (hs : S.Nonempty) (ht : S ⊆ T)
    (hu : ∀ g ∈ S, ∃ u : X ≃ₗᵢ[ℂ] X, ∀ x, r g x = u x)
    {B : ℝ} (hm : ∑ g ∈ T, ∑ i, ‖Q g i - r g (b i)‖ ^ 2 ≤ S.card * B) :
    (finrank ℂ (LinearMap.ker A) : ℝ) ≤ B := by
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ _g ∈ S, (finrank ℂ (LinearMap.ker A) : ℝ) := by simp
    _ ≤ ∑ g ∈ S, ∑ i, ‖Q g i - r g (b i)‖ ^ 2 := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨u, he⟩ := hu g hg
      simp_rw [he]
      exact codimension_le_error _ (b.map u) (Q g) fun x hx i => by
        rw [hq, LinearMap.mem_ker.mp hx, inner_zero_left]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg ht
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hm

end SharedLean.LinearTrace
