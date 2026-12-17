import ColmezArithmetic.ExtensionBaseRaynaud
import ColmezArithmetic.ExtensionBaseTorsion
import ColmezArithmetic.ExtensionBaseLocalChart
import Lib.CM.Integrality.RaynaudFundamentalCharacter

/-!
# Local Lie cyclicity from a CM exponential

At each residue characteristic we use the prime kernels over the chosen
valuation ring of the complex numbers. Their cotangent quotients give
separating rows in a common chart at the closed point.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix
open scoped Classical
namespace Colmez
attribute [local instance] Ideal.Quotient.field
open Generator
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {σ : L →+* ℂ} (U : CMExponential A e σ Λ)

include U in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1900000 in
theorem CMExponential.geometric_rows (hd : 2 * n = Module.finrank ℚ E)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    SpecialRows E σ A p := by
  unfold SpecialRows
  dsimp only
  intro κ _ _ W z m hz w hw
  obtain ⟨τ,rfl⟩ := embedding_over hw
  obtain ⟨χ,hχ,_⟩ := New.Raynaud.existsUnique_geometricFundamentalCharacter
    embValRing (residue_embedding τ p)
  exact raynaud_rows hz p _ (natCast_mem_placeOfEmb _) _ χ hχ
    (U.torsion_count hd (localBase σ p) (local_complex σ p) _)

include U in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2400000 in
theorem PrimitiveEigen.cyclicFrame (C : PrimitiveEigen A e)
    (sm : SmoothOfRelativeDimension n A.hom) (hd : 2 * n = Module.finrank ℚ E) :
    CyclicFrame e (lieLattice A C.z) := by
  exact C.cyclicFrame_of_rows σ sm fun p _ _ => U.geometric_rows hd p

end Colmez
