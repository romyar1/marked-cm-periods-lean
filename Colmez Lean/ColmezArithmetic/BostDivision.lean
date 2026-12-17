import ColmezArithmetic.BostScalar
import ColmezArithmetic.SeparationWeilFibre
import New.Derivatives.Vacuum.PrincipalThetaModel
import New.Derivatives.Vacuum.SignedDivisionCommutator

/-!
# Primitive finite readings of the signed integral theta section
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Refinement

variable {L E : Type} [Field L] [NumberField L] [Field E] [CMType E] [WeilData E]
    {σ : L →+* ℂ}

set_option maxHeartbeats 1500000 in
theorem division_readings (Q : PrincipalThetaModel L)
    (par : Q.line.picClass.ParallelogramLaw) (D : SignedCharts σ (Q.model par) E)
    (U : Uniformisation (fibre σ Q.group) (TorusSpace E))
    (hu : ∀ z, atGeneric (O := ℂ) U.expMap z ≫ (projection σ Q.group).left = (D.expMap z).left)
    {c : ℂ} (he : D.sectionFunction Q.section = sectionFn E c) :
    (∀ z, IsIntegral ℤ (vacuumAt E c z)) ∧ UnitReadings E c := by
  let V := stdSpace E Unit
  have hr : Set.range (vacuumAt E c) =
      Set.range (fun γ => ratShift γ (D.sectionFunction Q.section) 0) := by
    rw [he,show vacuumAt E c = (fun x => c * (stdSpace E Unit).vacElem (finVec x)) from rfl]
    simpa only [V,Space.smul_apply,smul_eq_mul,sectionFn] using
      (V.range_apply_finVec_eq_range_ratShift_entireTheta
        (V.finitePart.smul_mem c V.vacElem_mem_finitePart))
  constructor
  · intro z
    obtain ⟨γ,hγ⟩ := hr.subset ⟨z,rfl⟩
    change ratShift γ (D.sectionFunction Q.section) 0 = vacuumAt E c z at hγ
    rw [← hγ]
    exact (D.torsionCharts Q.isSection).isIntegral_ratShift Q.isSection γ
  intro p _ _
  let H := isGroupBaseChange_counit (O := ℤ) (A := Q.group) (New.Arakelov.complexBase σ)
  have hu' : D.expMap = (complexPointEquiv (M := Q.model par) H).toAddMonoidHom.comp U.expMap := by
    apply AddMonoidHom.ext
    intro z
    apply Over.OverMorphism.ext
    exact (hu z).symm.trans (complexPointEquiv_left (M := Q.model par) H (U.expMap z)).symm
  obtain ⟨γ,_,hγ⟩ := D.exists_unit_ratShift_of_markedUniformisation Q.isSection par H U hu'
    (Q.reduced_ne_zero σ par p)
  obtain ⟨z,hz⟩ := hr.symm.subset ⟨γ,rfl⟩
  exact ⟨z,by rw [hz]; exact hγ⟩

end Colmez.Vacuum
