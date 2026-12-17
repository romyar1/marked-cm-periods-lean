import ColmezArithmetic.FiberPolynomial
import ColmezArithmetic.Different

/-! The ideal over a single pair of embeddings of a possibly nonnormal
number field, factored in a Galois splitting field. -/
noncomputable section
open Finset New.Colmez SharedLean.CM NumberField
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

/-- Left composition of the labels by the splitting group. -/
scoped instance splittingAction : MulAction (K ≃ₐ[ℚ] K) (E →ₐ[ℚ] K) where
  smul g ρ := g.toAlgHom.comp ρ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev integralLabel (τ : E →ₐ[ℚ] K) : 𝓞 E →+* 𝓞 K :=
  RingOfIntegers.mapRingHom τ.toRingHom

variable [IsGalois ℚ K]

theorem exists_transport (τ ρ : E →ₐ[ℚ] K) : ∃ g : K ≃ₐ[ℚ] K, g • τ = ρ := by
  let _ := τ.toAlgebra
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  let g := AlgEquiv.ofBijective (ρ.liftNormal K) (AlgHom.normal_bijective ℚ K K _)
  refine ⟨g, AlgHom.ext fun x => ?_⟩
  exact ρ.liftNormal_commutes K x

theorem fixed_integer (τ : E →ₐ[ℚ] K) (y : 𝓞 K) :
    (∀ h : MulAction.stabilizer (K ≃ₐ[ℚ] K) τ, h.val • y = y) ↔
      ∃ a : 𝓞 E, integralLabel τ a = y := by
  constructor
  · intro hy
    let _ := τ.toAlgebra
    have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
    have := IsGalois.tower_top_of_isGalois ℚ E K
    have := IsGaloisGroup.of_isGalois E K
    have h := IsGaloisGroup.of_isFractionRing (K ≃ₐ[E] K) (𝓞 E) (𝓞 K) E K
    obtain ⟨a, ha⟩ := h.isInvariant.isInvariant y (fun g => hy
      ⟨g.restrictScalars ℚ, MulAction.mem_stabilizer_iff.mpr
        (AlgHom.ext fun x => g.commutes x)⟩)
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩ h
    exact Subtype.ext (AlgHom.congr_fun (MulAction.mem_stabilizer_iff.mp h.property) (a : E))

theorem fixedDifference_label (τ : E →ₐ[ℚ] K) (g : K ≃ₐ[ℚ] K) :
    fixedDifference g (MulAction.stabilizer (K ≃ₐ[ℚ] K) τ) (𝓞 K) =
      diffIdeal (integralLabel (g • τ)) (integralLabel τ) := by
  rw [fixedDifference, diffIdeal]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := (fixed_integer τ y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨integralLabel τ a, (fixed_integer τ _).mpr ⟨a, rfl⟩, rfl⟩

/-- The unrestricted fiber can be used here, since all terms outside
the inertia group have valuation zero. -/
theorem difference_over_fiber (hm : FullProduct (integerFamily K) 1)
    (τ ρ : E →ₐ[ℚ] K) (hne : ρ ≠ τ) :
    diffIdeal (integralLabel ρ) (integralLabel τ) =
      ∏ g : K ≃ₐ[ℚ] K with g • τ = ρ, conjugateDifference g (𝓞 K) := by
  let _ := integer_aut_faithful K
  obtain ⟨g, rfl⟩ := exists_transport τ ρ
  have hg : g ∉ MulAction.stabilizer (K ≃ₐ[ℚ] K) τ :=
    fun h => hne (MulAction.mem_stabilizer_iff.mp h)
  rw [← fixedDifference_label, fixedDifference_eq_prod _ hg hm]
  refine prod_bij (fun h _ => g * h.val) ?_ ?_ ?_ (by intro _ _; rfl)
  · intro h _
    exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.property]⟩
  · exact fun _ _ _ _ he => Subtype.ext (mul_left_cancel he)
  · intro b hb
    have he : g⁻¹ * b ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) τ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, (mem_filter.mp hb).2, inv_smul_smul]
    exact ⟨⟨_, he⟩, mem_univ _, mul_inv_cancel_left _ _⟩

end Colmez
