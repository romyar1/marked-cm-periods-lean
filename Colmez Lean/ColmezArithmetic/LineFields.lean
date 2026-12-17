import ColmezArithmetic.LineInduction
import SharedLean.CM.Galois
import Mathlib.FieldTheory.Galois.Abelian

/-!
# The fields in the odd induction argument

The inducing extension has abelian Galois group and totally real
base. The degree of that base is the number of archimedean factors
in the induced functional equation.
-/
noncomputable section
open NumberField SharedLean.CM IntermediateField Module
open scoped Classical
namespace Colmez
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] (x : K ≃ₐ[ℚ] K)

abbrev lineField := fixedField (pairGroup (conjugation K) x)

theorem lineField_real : IsTotallyReal (lineField x) := by
  apply (isTotallyReal_iff_le_maximalRealSubfield (E := (lineField x).toSubfield)).mpr
  intro y hy
  have he : IsCMField.complexConj K y = y :=
    (mem_fixedField_iff (pairGroup (conjugation K) x) y).mp hy _ (pair_contains _ _)
  apply (mem_maximalRealSubfield_iff y).mpr
  intro φ
  exact (IsCMField.complexEmbedding_complexConj K φ y).symm.trans (congrArg φ he)

variable [IsGalois ℚ K]

theorem lineField_abelian : IsAbelianGalois (lineField x) K := by
  have hg : IsGalois (lineField x) K := .tower_top_of_isGalois ℚ (lineField x) K
  have hm : IsMulCommutative (K ≃ₐ[lineField x] K) :=
    (subgroupEquivAlgEquiv (pairGroup (conjugation K) x)).isMulCommutative.mp (pair_comm _ _)
  exact {}

theorem lineField_degree : finrank ℚ (lineField x) = (pairGroup (conjugation K) x).index := by
  rw [lineField, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]

end Colmez
