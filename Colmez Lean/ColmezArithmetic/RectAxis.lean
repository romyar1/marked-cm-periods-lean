import ColmezArithmetic.RelativeAxis

/-!
# The relative different isolates one extension of a mark

An axis among the labels with fixed restriction to the smaller field has
the ideal of the relative different. This follows by splitting the
stabilizer product into the subgroup fixing the larger field and its
complement, before passing down to the possibly nonnormal field.
-/

noncomputable section
open Finset SharedLean.CM New.Colmez NumberField IsDedekindDomain
open scoped Classical
namespace Colmez.Rect
variable {E B K : Type} [Field E] [NumberField E] [Field B] [NumberField B]
    [Field K] [NumberField K] [IsGalois ℚ K] [Algebra E B]
local notation "G" => (K ≃ₐ[ℚ] K)

set_option maxHeartbeats 1600000 in
theorem relative_axis (a : E →ₐ[ℚ] B) (ha : ∀ x, a x = algebraMap E B x)
    (τ : B →ₐ[ℚ] K) :
    eigenIdeal (integralLabel (E := B) (K := K)) τ
      ((univ.erase τ).filter fun ρ => ρ.comp a = τ.comp a) =
    Ideal.map (integralLabel τ) (differentIdeal (𝓞 E) (𝓞 B)) := by
  let _ := integer_aut_faithful K
  let _ := τ.toAlgebra
  let _ := (τ.comp a).toAlgebra
  have : IsScalarTower E B K := IsScalarTower.of_algebraMap_eq fun x => congrArg τ (ha x)
  have h := integer_full_product K
  rw [fiber_projection h _ _ (by simp), subset_projection _ actionFamily_injective 1 h _ (by simp)]
  simp only [actionFamily_difference]
  have ht := differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 B) (𝓞 K)
  apply mul_left_cancel₀ (show differentIdeal (𝓞 B) (𝓞 K) ≠ 0 from differentIdeal_ne_bot)
  refine Eq.trans ?_ ht
  rw [relative_stabilizer τ,relative_stabilizer (τ.comp a)]
  let s := (univ.erase (1 : G)).filter fun g => g • (τ.comp a) = τ.comp a
  refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun g => g • τ = τ)
    (fun g => conjugateDifference g (𝓞 K)))
  congr 2
  · ext g
    have hsub (hg : g • τ = τ) : g • (τ.comp a) = τ.comp a :=
      congrArg (fun ρ : B →ₐ[ℚ] K => ρ.comp a) hg
    simp only [s,mem_filter,mem_erase,mem_univ,and_true]
    exact ⟨fun h => ⟨⟨h.1,hsub h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  · ext g
    have he : (g • τ).comp a = g • (τ.comp a) := rfl
    simp only [s,mem_filter,mem_erase,mem_univ,and_true,true_and,he]
    exact ⟨fun h => ⟨⟨fun e => h.1 (by rw [e,one_smul]),h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩

end Colmez.Rect
