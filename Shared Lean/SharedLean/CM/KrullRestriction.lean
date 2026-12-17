import SharedLean.CM.Inflation
import SharedLean.CM.Galois
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.LocallyConstant.Basic

/-! # Restriction to a normal number field in the Krull topology -/
noncomputable section
open NumberField Topology
namespace SharedLean.CM
variable {K L : Type*} [Field K] [NumberField K] [Normal ℚ K] [Field L] [Algebra ℚ L]

theorem restrictAlong_locallyConstant (j : K →ₐ[ℚ] L) :
    IsLocallyConstant (restrictAlong j) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro s hs
  have h : (1 : K ≃ₐ[ℚ] K) ∈ s := by simpa only [map_one] using mem_of_mem_nhds hs
  let : FiniteDimensional ℚ j.fieldRange := Module.Finite.equiv (AlgEquiv.ofInjectiveField j).toLinearEquiv
  apply Filter.mem_of_superset (j.fieldRange.fixingSubgroup_isOpen.mem_nhds
    (j.fieldRange.fixingSubgroup.one_mem : (1 : L ≃ₐ[ℚ] L) ∈ j.fieldRange.fixingSubgroup))
  intro g hg
  have he : restrictAlong j g = 1 := by
    apply AlgEquiv.ext
    intro x
    have hx : g (j x) = j x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ ⟨x,rfl⟩
    exact j.injective ((restrictAlong_apply j g x).trans hx)
  exact Set.mem_preimage.mpr (he.symm ▸ h)

variable [Normal ℚ L] [IsCMField K]

theorem restrict_conjugation (j : K →ₐ[ℚ] L) (ω : L →ₐ[ℚ] ℂ) :
    restrictAlong j (restrictAlong ω (Complex.conjAe.restrictScalars ℚ)) = (conjugation K).val := by
  rw [restrictAlong_comp]
  apply AlgEquiv.ext
  intro x
  exact (ω.comp j).injective ((restrictAlong_apply (ω.comp j) _ x).trans
    (IsCMField.complexEmbedding_complexConj K (ω.comp j).toRingHom x).symm)

end SharedLean.CM
