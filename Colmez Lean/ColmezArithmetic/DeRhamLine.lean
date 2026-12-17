import ColmezArithmetic.IntegralHodge
import SharedLean.CM.SaturatedLine

/-!
# Integral de Rham cohomology as an invertible module

Use the rank-one assertion of Colmez II.1.2 and the saturated Hodge
inclusion. The entire line may be nontrivial. The local embeddings,
their splittings and all the generators for the index formula follow
from these two properties.
-/
noncomputable section
open NumberField Module SharedLean.CM New.Colmez
open scoped Classical TensorProduct
namespace Colmez
variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L)) (hs : StableLie e M)

def DeRhamLine (hs : StableLie e M) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Module (𝓞 L) H)
    (_ : Module (DeRhamFiber E (𝓞 L)) H) (_ : IsScalarTower (𝓞 L) (DeRhamFiber E (𝓞 L)) H)
    (_ : Module.Invertible (DeRhamFiber E (𝓞 L)) H) (j : Dual (𝓞 L) M →ₗ[𝓞 L] H),
    Function.Injective j ∧ Module.IsTorsionFree (𝓞 L) (H ⧸ LinearMap.range j) ∧
    ∀ (a : 𝓞 E) (ξ : Dual (𝓞 L) M),
      j (ξ ∘ₗ latticeAction (fun i => integralLabel (e i)) M hs a) =
        ((1 : 𝓞 L) ⊗ₜ[ℤ] a) • j ξ

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1200000 in
theorem integral_of_line (h : DeRhamLine e M hs) : IntegralHodge e M hs := by
  obtain ⟨H,hH,hR,hD,hT,hI,j,hj,ht,he⟩ := h
  intro P hp
  obtain ⟨f,g,d,hd,hsplit,hf⟩ := specialize_saturated_line (S := DeRhamFiber E (𝓞 L))
    P j hj ht
  exact ⟨f,g,d,hd,hsplit,fun a => hf ((1 : 𝓞 L) ⊗ₜ[ℤ] a)
    (latticeAction (fun i => integralLabel (e i)) M hs a).dualMap (he a)⟩

theorem frame_of_line [DecidableEq ι] (hfg : M.FG) (h : DeRhamLine e M hs)
    (hp : ∀ (i : ι) (y : L), Pi.single i y ∈ M ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    CyclicFrame e M :=
  frame_of_integral e M hs hfg (integral_of_line e M hs h) hp

end Colmez
