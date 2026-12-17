import ColmezArithmetic.MeasuredTrace
import ColmezArithmetic.MeasuredSplit

/-!
# Local integral Hodge inclusions on the actual Lie lattice

The map from the CM algebra to a local cyclic orbit intertwines each
integral multiplication. Its transpose is the lifted differential
used for the period. The local splittings give IntegralHodge without
asking for a global generator of the Lie lattice or the codifferent.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct
open scoped Classical TensorProduct
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)}
    (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) (ρ₀ : E →ₐ[ℚ] K)
    {P : Ideal (𝓞 L)} (F : LocalFrame (fun j => φ.comp (τ j)) M P)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M)

def tensorOrbit : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] M :=
  (orbitMap τ φ F hM).comp (tensorOrder φ ρ₀).toLinearMap

theorem tensorOrbit_apply (r : DeRhamFiber E (𝓞 L)) (i : ι) :
    (tensorOrbit τ φ ρ₀ F hM r).val i = lifted τ F.m i (tensorField E φ r) := rfl

theorem tensorOrbit_one (a : 𝓞 E) (i : ι) :
    (tensorOrbit τ φ ρ₀ F hM ((1 : 𝓞 L) ⊗ₜ[ℤ] a)).val i = φ (τ i a) * F.m i := by
  change ((tensorValues E φ ((1 : 𝓞 L) ⊗ₜ[ℤ] a) (τ i)) : L) * F.m i = _
  rw [tensorValues_one]
  rfl

theorem tensorOrbit_action (a : 𝓞 E) :
    tensorOrbit τ φ ρ₀ F hM ∘ₗ deRhamAction E (𝓞 L) a =
      latticeAction (fun i => integralLabel (φ.comp (τ i))) M hM.stable a ∘ₗ
        tensorOrbit τ φ ρ₀ F hM := by
  apply (TensorProduct.isBaseChange ℤ (𝓞 E) (𝓞 L)).algHom_ext
  intro b
  refine Subtype.ext (funext fun i => ?_)
  change (tensorOrbit τ φ ρ₀ F hM (((1 : 𝓞 L) ⊗ₜ[ℤ] a) * ((1 : 𝓞 L) ⊗ₜ[ℤ] b))).val i =
    φ (τ i a) * (tensorOrbit τ φ ρ₀ F hM ((1 : 𝓞 L) ⊗ₜ[ℤ] b)).val i
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,tensorOrbit_one,tensorOrbit_one]
  change φ (τ i ((a : E) * b)) * _ = _
  rw [map_mul,map_mul,mul_assoc]

include ρ₀ in
theorem hodge_of_frame (hfg : M.FG) : IntegralHodge (fun j => φ.comp (τ j)) M hM.stable := by
  apply hodge_of_quotients _ _ _ hfg
  intro P hP
  obtain ⟨G⟩ := local_frame hM hfg P hP
  refine ⟨tensorOrbit τ φ ρ₀ G hM,G.s,G.unit,fun v => ?_,tensorOrbit_action τ φ ρ₀ G hM⟩
  obtain ⟨r,hr⟩ := orbit_covers τ φ G hM v
  obtain ⟨t,rfl⟩ := (tensorOrder φ ρ₀).surjective r
  exact ⟨t,hr⟩

end Colmez.Measured
