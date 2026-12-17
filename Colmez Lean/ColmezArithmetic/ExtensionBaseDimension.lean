import ColmezArithmetic.GraphFibre
import Lib.Shimura.AbelianScheme.NumberRingDimension
import Lib.Shimura.Uniformisation.LieExponential

/-!
# The relative dimension is determined by one exponential

The relative dimension is constant over the ring of integers. On one
complex fibre it equals the dimension of the specified cover.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ Λ)

include U in
set_option maxHeartbeats 800000 in
theorem dimension : SmoothOfRelativeDimension n A.hom := by
  obtain ⟨d,hd⟩ := IsAbelianScheme.exists_relativeDimension_numberRing A
  have hf : SmoothOfRelativeDimension d (fibre σ A).hom :=
    MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)).isPullback hd
  have he := U.uniform.finrank_eq_relativeDimension hf
  rw [Module.finrank_fin_fun] at he
  exact he.symm ▸ hd

end Colmez.CMExponential
