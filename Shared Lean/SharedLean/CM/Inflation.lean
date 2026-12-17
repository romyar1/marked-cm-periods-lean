import SharedLean.CM.Types
import Mathlib.FieldTheory.Normal.Basic

/-!
# Restriction of automorphisms and inflation of class functions

Fix the embedding of each field, rather than an implicit instance of
the intermediate algebra. Composition of restriction is then a theorem
for arbitrary choices of the two embeddings.
-/
noncomputable section
open Finset
namespace SharedLean.CM
variable {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]

theorem av_inflate (q : G →* H) (hq : Function.Surjective q) (f : H → ℂ) :
    av (f ∘ q) = av f ∘ q := by
  funext g
  let v (t : H) := f (t * q g * t⁻¹)
  have he (t : H) : (∑ s : G, v (q s * t)) = ∑ s : G, v (q s) := by
    obtain ⟨s, rfl⟩ := hq t
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight s) (v ∘ q)
  have hs : (Fintype.card H : ℂ) * ∑ s : G, v (q s) =
      Fintype.card G * ∑ t : H, v t := by
    have hv (s : G) : (∑ t : H, v (q s * t)) = ∑ t : H, v t :=
      Equiv.sum_comp (Equiv.mulLeft (q s)) v
    have h := sum_comm (s := univ) (t := univ) (f := fun t s => v (q s * t))
    simpa only [he, hv, sum_const, card_univ, nsmul_eq_mul] using h
  simp only [av_apply, Function.comp_apply, map_mul, map_inv]
  change (Fintype.card G : ℂ)⁻¹ * ∑ s : G, v (q s) =
    (Fintype.card H : ℂ)⁻¹ * ∑ t : H, v t
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  exact (mul_comm _ _).trans hs

variable {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra ℚ M] [Normal ℚ K]

def restrictAlong (φ : K →ₐ[ℚ] L) : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K) :=
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  AlgEquiv.restrictNormalHom K

theorem restrictAlong_apply (φ : K →ₐ[ℚ] L) (g : L ≃ₐ[ℚ] L) (x : K) :
    φ (restrictAlong φ g x) = g (φ x) := by
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  exact g.restrictNormal_commutes K x

variable [Normal ℚ L]

theorem restrictAlong_surjective (φ : K →ₐ[ℚ] L) : Function.Surjective (restrictAlong φ) := by
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  exact AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) L

theorem restrictAlong_comp (φ : K →ₐ[ℚ] L) (ψ : L →ₐ[ℚ] M) (g : M ≃ₐ[ℚ] M) :
    restrictAlong φ (restrictAlong ψ g) = restrictAlong (ψ.comp φ) g := by
  apply AlgEquiv.ext
  intro x
  apply (ψ.comp φ).injective
  exact (congrArg ψ (restrictAlong_apply φ (restrictAlong ψ g) x)).trans
    ((restrictAlong_apply ψ g (φ x)).trans (restrictAlong_apply (ψ.comp φ) g x).symm)

end SharedLean.CM
