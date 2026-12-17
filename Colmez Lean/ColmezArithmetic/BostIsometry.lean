import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.Weil.Construction.ThetaDictionary

/-!
# Orthogonal columns above each base place give an isometry

We generalize the row argument for Axiom Math, c578e9b1, Apache 2.0,
`New/Derivatives/Vacuum/RelativeThetaUpper.lean`, lines 858–870, 900–965,
to arbitrary finite index sets and an arbitrary map of rows.
-/

noncomputable section
namespace Colmez.Vacuum

open New Finset
open scoped Classical ComplexConjugate

variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J]
    (row : I → R) (a : J → I → ℂ)

def sumRow (j : J) : (I → ℂ) →L[ℂ] (R → ℂ) :=
  ContinuousLinearMap.pi fun r => ∑ i : I,
    (if row i = r then a j i else 0) • ContinuousLinearMap.proj i

omit [Fintype R] [Fintype J] in
theorem sumRow_apply (j : J) (u : I → ℂ) (r : R) :
    sumRow row a j u r = ∑ i, if row i = r then a j i * u i else 0 := by
  simp only [sumRow,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,ite_mul,zero_mul]

def Tight : Prop :=
  ∀ i k, row i = row k → ∑ j, conj (a j i) * a j k = if i = k then 1 else 0

private theorem by_row (b c : I → ℂ) :
    ∑ r, (∑ i, if row i = r then b i else 0) * (∑ k, if row k = r then c k else 0) =
      ∑ i, ∑ k, if row i = row k then b i * c k else 0 := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp [ite_mul,mul_ite,eq_comm]

theorem sumRow_form (h : Tight row a) :
    fockForm I = ∑ j, RealComplexForm.pullForm (sumRow row a j) (fockForm R) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have ht (j : J) :
      RealComplexForm.pullForm (sumRow row a j) (fockForm R) u v =
      ∑ i, ∑ k, if row i = row k then
        conj (a j i * u i) * (a j k * v k) else 0 := by
    rw [RealComplexForm.pullForm_apply_apply,fockForm_apply,dotProduct,← by_row]
    refine sum_congr rfl fun r _ => ?_
    simp only [Pi.star_apply,sumRow_apply,RCLike.star_def,map_sum]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have he (i k : I) :
      ∑ j, (if row i = row k then conj (a j i * u i) * (a j k * v k) else 0) =
        if i = k then conj (u i) * v i else 0 := by
    by_cases hr : row i = row k
    · have hm (j : J) : conj (a j i * u i) * (a j k * v k) =
          conj (u i) * v k * (conj (a j i) * a j k) := by rw [map_mul]; ring
      simp only [hr,ite_true,hm,← mul_sum,h i k hr]
      split_ifs with e
      · simp [e]
      · simp
    · have hne : i ≠ k := fun e => hr (congrArg row e)
      simp [hr,hne]
  rw [_root_.sum_apply,_root_.sum_apply,fockForm_apply,dotProduct]
  simp only [ht]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_congr rfl fun k _ => he i k]
  simp [RCLike.star_def]

end Colmez.Vacuum
