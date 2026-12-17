import ColmezArithmetic.GoodFibreMap
import ColmezArithmetic.GoodJacobianPairing
import ColmezArithmetic.GoodLocalMap

/-!
# Reducing integral tangent coordinates at the finite model embedding
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField IsLocalRing
open scoped Matrix Classical
attribute [local instance] periodPrime
attribute [local instance] Ideal.Quotient.field

variable {L M I T : Type} [Field L] [NumberField L] [AddCommGroup M] [Module (𝓞 L) M]
    [Fintype I] (p : Nat.Primes) (φ : L →+* PadicAlgCl p.val)

/-- An integral matrix evaluation of a linear embedding of the Lie
lattice reduces to a linear map on its special fibre. -/
theorem tangent_reduction {J : Matrix T I ℂ_[p.val]} {x : M → I → ℂ_[p.val]}
    (ha : ∀ m n, x (m+n) = x m + x n)
    (hs : ∀ (b : 𝓞 L) m, x (b • m) = (integralAt p φ b).val • x m)
    {u : M → T → valRingCp p.val} (hu : ∀ m t, (u m t : ℂ_[p.val]) = (J *ᵥ x m) t) :
    let P := (placeOfEmb φ).asIdeal
    letI := (residueEmbedding p φ (placeOfEmb φ) rfl).toAlgebra
    ∃ g : (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) →ₗ[𝓞 L ⧸ P] (T → ResidueField (valRingCp p.val)),
      ∀ m, g (Submodule.Quotient.mk m) = specialVector (u m) := by
  let P := (placeOfEmb φ).asIdeal
  let := (residueEmbedding p φ (placeOfEmb φ) rfl).toAlgebra
  have h₁ (m n : M) (t : T) : u (m+n) t = u m t + u n t := by
    apply Subtype.ext
    rw [Subring.coe_add,hu,hu,hu,ha,Matrix.mulVec_add,Pi.add_apply]
  have h₂ (b : 𝓞 L) (m : M) (t : T) : u (b • m) t = integralAt p φ b * u m t := by
    apply Subtype.ext
    rw [Subring.coe_mul,hu,hu,hs,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  let f : M →ₛₗ[Ideal.Quotient.mk P] (T → ResidueField (valRingCp p.val)) :=
    { toFun := fun m => specialVector (u m)
      map_add' := fun m n => funext fun t => by
        simp only [specialVector,h₁,map_add,Pi.add_apply]
      map_smul' := fun b m => funext fun t => by
        rw [Pi.smul_apply]
        change residue (valRingCp p.val) (u (b • m) t) =
          residue (valRingCp p.val) (integralAt p φ b) * residue (valRingCp p.val) (u m t)
        rw [h₂,map_mul] }
  exact descend_special P f

end Colmez.Local.Good
