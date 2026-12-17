import ColmezArithmetic.GoodReadingJet
import Lib.Shimura.ArcExtension

/-!
# A valuative arc over the actual local coefficient ring
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New CategoryTheory AlgebraicGeometry CommRingCat

variable {p : ℕ} [Fact p.Prime] (ξ : ℂ ≃+* ℂ_[p])

/-- Use the chosen comparison as the fraction field identification. The
integral coefficient ring remains the very same valuation ring used by
the smooth chart and by the p-adic estimates. -/
@[instance_reducible] def localArc : ValuativeArc (valRingCp p) := by
  letI : Algebra (valRingCp p) ℂ := (complexScalar ξ).toAlgebra
  let f : ℂ_[p] ≃ₐ[valRingCp p] ℂ := { ξ.symm with commutes' := fun _ => rfl }
  letI : IsFractionRing (valRingCp p) ℂ := IsFractionRing.of_algEquiv f
  exact { genericPt := specMap (complexScalar ξ) }

theorem localArc_generic : (localArc ξ).genericPt = specMap (complexScalar ξ) := rfl

theorem localArc_map (x : valRingCp p) :
    let _ := localArc ξ
    ξ (algebraMap (valRingCp p) ℂ x) = (x : ℂ_[p]) := by
  exact ξ.apply_symm_apply _

end Colmez.Local.FrameReading
