import ColmezArithmetic.FiberOrder
import ColmezArithmetic.Hilbert

/-!
# The axis for a nonnormal CM field in its Galois closure

A full splitting-group product breaks into the relative different and
the product indexed by automorphisms moving the mark. Transitivity then
identifies the latter with the extension of the absolute different of
the smaller field.
-/
noncomputable section
open Finset SharedLean.CM New.Colmez NumberField IsDedekindDomain
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)
local notation "τ𝓞" => (integralLabel (E := E) (K := K))

theorem relative_different_product [Algebra E K] [IsGalois E K] :
    differentIdeal (𝓞 E) (𝓞 K) = ∏ g ∈ univ.erase (1 : K ≃ₐ[E] K),
      conjugateDifference g (𝓞 K) := by
  let _ : FaithfulSMul (K ≃ₐ[E] K) (𝓞 K) := IsGaloisGroup.faithful (𝓞 E)
  let τ := MulSemiringAction.toRingHom (K ≃ₐ[E] K) (𝓞 K)
  have he : eigenProd τ 1 = ∏ g ∈ univ.erase (1 : K ≃ₐ[E] K),
      conjugateDifference g (𝓞 K) := by
    simp only [eigenProd, τ, actionFamily_difference]
  rw [← he]
  have hn : eigenProd τ 1 ≠ ⊥ := eigenProd_ne_bot actionFamily_injective 1
  have h (w : HeightOneSpectrum (𝓞 K)) :
      multiplicity w.asIdeal (eigenProd τ 1) =
        multiplicity w.asIdeal (differentIdeal (𝓞 E) (𝓞 K)) := by
    rw [w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := E)]
    exact multiplicity_eq_of_emultiplicity_eq_some
      (action_product_exponent (Γ := K ≃ₐ[E] K) (Ideal.prime_of_isPrime w.ne_bot w.isPrime))
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity differentIdeal_ne_bot]
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hn]
  exact finprod_congr fun w => by rw [h w]

variable [IsGalois ℚ K]

theorem relative_stabilizer (τ : X) :
    let _ := τ.toAlgebra
    differentIdeal (𝓞 E) (𝓞 K) =
      ∏ g ∈ univ.erase (1 : G) with g • τ = τ, conjugateDifference g (𝓞 K) := by
  let _ := τ.toAlgebra
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  have := IsGalois.tower_top_of_isGalois ℚ E K
  dsimp only
  rw [relative_different_product]
  refine prod_bij (fun g _ => g.restrictScalars ℚ) ?_ ?_ ?_ (by intro _ _; rfl)
  · intro g hg
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => (mem_erase.mp hg).1
      (AlgEquiv.restrictScalars_injective ℚ he), mem_univ _⟩, AlgHom.ext fun x => g.commutes x⟩
  · exact fun _ _ _ _ he => AlgEquiv.restrictScalars_injective ℚ he
  · intro g hg
    let h : K ≃ₐ[E] K := AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
      (fun x => AlgHom.congr_fun (mem_filter.mp hg).2 x)
    refine ⟨h, mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
    intro e
    exact (mem_erase.mp (mem_filter.mp hg).1).1 (congrArg (AlgEquiv.restrictScalars ℚ) e)

/-- The coordinate ideal of the full de Rham axis, computed in the
splitting field, for an arbitrary marked embedding. -/
theorem full_label_axis (τ : X) :
    eigenIdeal τ𝓞 τ (univ.erase τ) =
      Ideal.map (integralLabel τ) (differentIdeal ℤ (𝓞 E)) := by
  let _ := integer_aut_faithful K
  let _ := τ.toAlgebra
  have h := integer_full_product K
  have he : differentIdeal ℤ (𝓞 K) = ∏ g ∈ univ.erase (1 : G),
      conjugateDifference g (𝓞 K) := by
    unfold FullProduct at h
    rw [full_axis_eq_different] at h
    simpa only [integerFamily, actionFamily_difference] using h
  rw [fiber_projection h _ _ (notMem_erase _ _),
    subset_projection _ actionFamily_injective 1 h _ (by simp)]
  simp only [actionFamily_difference]
  have ht := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E) (𝓞 K)
  apply mul_left_cancel₀ (show differentIdeal (𝓞 E) (𝓞 K) ≠ 0 from differentIdeal_ne_bot)
  refine Eq.trans ?_ ht
  rw [he, relative_stabilizer τ]
  refine Eq.trans ?_ (prod_filter_mul_prod_filter_not (univ.erase (1 : G)) (fun g => g • τ = τ)
    (fun g => conjugateDifference g (𝓞 K)))
  congr 2
  ext g
  by_cases hg : g = 1 <;> simp [hg]

end Colmez
