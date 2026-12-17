import ColmezArithmetic.ExtensionBasePlace
import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.CM.Colmez.BaseChangeChart

/-!
# One geometric valuation ring and its residue embeddings

The reduction of each integral embedding has kernel exactly the prime
selected by the place. The same map supplies the residue character for
the endomorphism field and the special fibre of the Lie chart.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Generator
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]

def localMap : 𝓞 K →+* embValRing (p := p) :=
  (σ.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ))

abbrev localBase : Spec (of (embValRing (p := p))) ⟶ Spec (of (𝓞 K)) :=
  specMap (localMap σ p)

omit [NumberField K] in
theorem local_complex :
    specMap (algebraMap (embValRing (p := p)) ℂ) ≫ localBase σ p = complexBase σ := by
  unfold localBase complexBase specMap
  rw [← Spec.map_comp]
  rfl

theorem residue_kernel :
    RingHom.ker ((IsLocalRing.residue (embValRing (p := p))).comp (localMap σ p)) =
      (placeOfEmb (ιₚ.comp σ)).asIdeal := by
  ext x
  rw [RingHom.mem_ker,RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff,mem_placeOfEmb]
  rfl

def residue_embedding :
    𝓞 K ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal →+* IsLocalRing.ResidueField (embValRing (p := p)) :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue _).comp (localMap σ p))
    (fun _ h => RingHom.mem_ker.mp ((residue_kernel σ p).symm ▸ h))

end Colmez.Generator
