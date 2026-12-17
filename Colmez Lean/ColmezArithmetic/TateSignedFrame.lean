import ColmezArithmetic.TateScalarReduction
import New.Derivatives.Vacuum.MarkedSignedFibrePairing

/-!
# The signed frame gives a polarized Tate scalar

The commutator on the division classes determines the norm of the
transport. The polarizer ratio is computed before any bottom descent.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K E : Type} [Field K] [Field E] [CMType E] [W : WeilData E]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    (ρ : ℂ ≃+* ℂ)

omit W in
theorem cyclotomic_tate : (CMType.tateCyclotomicIdele E ρ).val =
    (cyclotomic E ρ).val.val := by
  apply eq_of_forall_ψf_mul_eq
  intro z
  apply Subtype.ext
  rw [mul_comm z,mul_comm z,← map_additive]
  exact (ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit ρ E z).symm

variable [W' : WeilData (Fibre E ρ)] [ModuleObj (𝓞 E) M.group]
    (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (ρ.toRingHom.comp η) M (Fibre E ρ))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    (law : M.line.picClass.ParallelogramLaw)

def signedUnit : (Ô E)ˣ :=
  (existsUnique_conjugateTorsionUnit ρ C D hC hD).choose

def signedIdele : (𝔸f E)ˣ :=
  markedPairFrame (CMType.conjBy (E := E) ρ).toPlaceEmbedding (signedUnit ρ C D hC hD)

include law in
theorem signed_norm :
    (signedIdele ρ C D hC hD).val * star (signedIdele ρ C D hC hD).val =
      (cyclotomic E ρ).val.val * algebraMap E (𝔸f E) (W.j / (show E from W'.j)) := by
  rw [← cyclotomic_tate,div_eq_mul_inv]
  exact congrArg Units.val (signedFrame_mul_star ρ C D hC hD law)

def signedTate (hp : M.line.picClass.ParallelogramLaw) : RawTate E E ρ where
  u := signedIdele ρ C D hC hD
  t := W.j / (show E from W'.j)
  norm := by
    change adeleMap (RingHom.id E) _ * star (adeleMap (RingHom.id E) _) = _
    rw [adeleMap_id]
    exact signed_norm ρ C D hC hD hp
  positive v := by
    rw [div_div_cancel₀ W.j_ne_zero,← places_apply E ρ v]
    exact W'.im_pos _

end Colmez.Vacuum
