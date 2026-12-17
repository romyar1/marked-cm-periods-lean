import ColmezArithmetic.GoodResiduePeriod
import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# The residue homomorphism of an actual p-adic embedding
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField IsLocalRing
open scoped Classical

attribute [local instance] periodPrime
variable {E : Type} [Field E] [NumberField E]
    (p : Nat.Primes) (φ : E →+* PadicAlgCl p.val)

/-- The integral values under one p-adic embedding. -/
def integralAt : 𝓞 E →+* valRingCp p.val :=
  (UniformSpace.Completion.coeRingHom.comp (φ.comp (algebraMap (𝓞 E) E))).codRestrict
    (valRingCp p.val) fun x => by
      change ‖(φ x : ℂ_[p.val])‖ ≤ 1
      rw [PadicComplex.norm_extends]
      exact norm_le_one_of_isIntegral φ x.prop

def reductionAt : 𝓞 E →+* ResidueField (valRingCp p.val) :=
  (residue (valRingCp p.val)).comp (integralAt p φ)

theorem cp_residue_eq (x y : valRingCp p.val) :
    residue (valRingCp p.val) x = residue (valRingCp p.val) y ↔
      ‖(x : ℂ_[p.val]) - (y : ℂ_[p.val])‖ < 1 :=
  residue_eq_iff_valuation_sub_lt_one

theorem reductionAt_zero (x : 𝓞 E) :
    reductionAt p φ x = 0 ↔ x ∈ (placeOfEmb φ).asIdeal := by
  rw [reductionAt,RingHom.comp_apply,← map_zero (residue (valRingCp p.val)),
    cp_residue_eq,mem_placeOfEmb]
  change ‖(φ x : ℂ_[p.val]) - 0‖ < 1 ↔ ‖φ x‖ < 1
  rw [sub_zero,PadicComplex.norm_extends]

theorem reductionAt_eq (x y : 𝓞 E) :
    reductionAt p φ x = reductionAt p φ y ↔ x - y ∈ (placeOfEmb φ).asIdeal := by
  rw [← sub_eq_zero,← map_sub,reductionAt_zero]

def residueEmbedding (w : FinPlace E) (hw : placeOfEmb φ = w) :
    𝓞 E ⧸ w.asIdeal →+* ResidueField (valRingCp p.val) :=
  Ideal.Quotient.lift _ (reductionAt p φ) (fun z hz => (reductionAt_zero p φ z).mpr (hw.symm ▸ hz))


end Colmez.Local.Good
