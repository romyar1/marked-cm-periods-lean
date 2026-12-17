import ColmezArithmetic.MeasuredChange

/-!
# Retractions and equivariance for the two local Hodge maps

The maps into the order and its dual have retractions after multiplication
by explicit scalars outside the chosen prime. Both intertwine the integral
CM action. The ambient pairing is evaluation in a finite free module.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct
open scoped Classical TensorProduct
namespace Colmez.Measured

variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} {P : Ideal (𝓞 L)}
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) (ρ₀ : E →ₐ[ℚ] K)
    (F : LocalFrame (fun j => φ.comp (τ j)) M P)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (C : LocalChange E L P)

def toDual : Dual (𝓞 L) M →ₗ[𝓞 L] Dual (𝓞 L) (DeRhamFiber E (𝓞 L)) :=
  (tensorOrbit τ φ ρ₀ F hM).dualMap

def toOrder : Dual (𝓞 L) M →ₗ[𝓞 L] DeRhamFiber E (𝓞 L) :=
  C.T ∘ₗ toDual τ φ ρ₀ F hM

theorem toDual_action (a : 𝓞 E) (ξ : Dual (𝓞 L) M) :
    toDual τ φ ρ₀ F hM (ξ ∘ₗ latticeAction (fun i => integralLabel (φ.comp (τ i))) M hM.stable a) =
      toDual τ φ ρ₀ F hM ξ ∘ₗ deRhamAction E (𝓞 L) a := by
  change (ξ ∘ₗ _) ∘ₗ tensorOrbit τ φ ρ₀ F hM = (ξ ∘ₗ tensorOrbit τ φ ρ₀ F hM) ∘ₗ _
  rw [LinearMap.comp_assoc,← tensorOrbit_action,LinearMap.comp_assoc]

theorem toOrder_action (a : 𝓞 E) (ξ : Dual (𝓞 L) M) :
    toOrder τ φ ρ₀ F hM C (ξ ∘ₗ latticeAction (fun i => integralLabel (φ.comp (τ i))) M hM.stable a) =
      deRhamAction E (𝓞 L) a (toOrder τ φ ρ₀ F hM C ξ) := by
  rw [toOrder,LinearMap.comp_apply,LinearMap.comp_apply,toDual_action,C.action]

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1100000 in
theorem toDual_split (hfg : M.FG) :
    ∃ g : Dual (𝓞 L) (DeRhamFiber E (𝓞 L)) →ₗ[𝓞 L] Dual (𝓞 L) M,
      ∀ ξ, g (toDual τ φ ρ₀ F hM ξ) = F.s • ξ := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.FinitePresentation (𝓞 L) M := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) M := Module.Flat.projective_of_finitePresentation
  have hq (v : M) : ∃ r, tensorOrbit τ φ ρ₀ F hM r = F.s • v := by
    obtain ⟨r,hr⟩ := orbit_covers τ φ F hM v
    obtain ⟨t,rfl⟩ := (tensorOrder φ ρ₀).surjective r
    exact ⟨t,hr⟩
  obtain ⟨w,hw⟩ := section_up_to _ _ hq
  exact ⟨w.dualMap,fun ξ => LinearMap.ext fun z => (congrArg ξ (hw z)).trans (map_smul ξ F.s z)⟩

theorem toOrder_split (hfg : M.FG) :
    ∃ g : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] Dual (𝓞 L) M,
      ∀ ξ, g (toOrder τ φ ρ₀ F hM C ξ) = (C.d * F.s) • ξ := by
  obtain ⟨w,hw⟩ := toDual_split τ φ ρ₀ F hM hfg
  refine ⟨w ∘ₗ C.U,fun ξ => ?_⟩
  rw [toOrder,LinearMap.comp_apply,LinearMap.comp_apply,C.back,map_smul,hw,mul_smul]

end Colmez.Measured
