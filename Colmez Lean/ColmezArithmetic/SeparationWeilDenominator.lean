import ColmezArithmetic.SeparationWeilFractional
import ColmezArithmetic.SeparationWeilCubical

/-!
# A common denominator from one two-division evaluation

All integral sections have integral normalized values at torsion
points. A single nonzero such value bounds the coefficient ratios of
all sections simultaneously.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum.SectionLine
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {σ : L →+* ℂ} {D : CubicalFibreModel (Spec (of (𝓞 L)))} (U : SignedCharts σ D E)

set_option maxHeartbeats 1300000 in
theorem integral_ratios (hu : Function.Surjective U.expMap) {s : D.line.H0 (𝓞 L)} (hs : s ≠ 0) :
    ∃ v : ℂ, v ≠ 0 ∧ IsIntegral ℤ v ∧
      ∀ (t : D.line.H0 (𝓞 L)) (c : L), Proportional σ s t (σ c) → IsIntegral ℤ (σ c * v) := by
  have hn : U.sectionFunction s.val ≠ 0 := by
    obtain ⟨p,i,hi,hne⟩ := nonzero σ s hs
    obtain ⟨z,rfl⟩ := hu p
    intro he
    have h := congrFun he z
    rw [U.sectionFunction_eq s.property.1 hi] at h
    exact mul_ne_zero (U.nonzero _ _ hi) hne h
  obtain ⟨γ,_,hγ⟩ := exists_twoTorsion_ratShift_ne_zero hn (U.isThetaFunction s.property.1)
  refine ⟨_,hγ,(U.torsionCharts s.property.1).isIntegral_ratShift s.property.1 γ,?_⟩
  intro t c hp
  have he : U.sectionFunction t.val = σ c • U.sectionFunction s.val := by
    funext z
    obtain ⟨i,hi⟩ := D.line.exists_landsIn (U.point z)
    rw [Pi.smul_apply,U.sectionFunction_eq t.property.1 hi,U.sectionFunction_eq s.property.1 hi,
      smul_eq_mul,hp (U.expMap z) i hi,mul_left_comm]
  have h := (U.torsionCharts t.property.1).isIntegral_ratShift t.property.1 γ
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h

end Colmez.Vacuum.SectionLine
