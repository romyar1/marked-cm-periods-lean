import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Section 11.1. Lattice cost of clearing a list of columns

Over a discrete valuation ring, a list in the source lattice need not be
a basis and may even have repetitions. The determinant cost of clearing
the whole list into a finite-colength submodule is at most that colength.
-/

noncomputable section

namespace Colmez

open Module Submodule IsDiscreteValuationRing

variable {R M W I : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The quotient of the coefficient module embeds in the quotient of the
source. -/
theorem length_comap_le [AddCommGroup W] [Module R W]
    (S : Submodule R M) (f : W →ₗ[R] M) :
    Module.length R (W ⧸ S.comap f) ≤ Module.length R (M ⧸ S) := by
  let g := S.mkQ.comp f
  have hk : LinearMap.ker g = S.comap f := by rw [LinearMap.ker_comp, S.ker_mkQ]
  rw [← hk, g.quotKerEquivRange.length_eq]
  exact Module.length_le_of_injective g.range.subtype g.range.subtype_injective

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- A finite-length module over a DVR has rank zero. -/
theorem rank_zero_of_length_lt_top (h : Module.length R M < ⊤) :
    Module.rank R M = 0 := by
  by_contra hne
  obtain ⟨f, hf⟩ := Module.one_le_rank_iff.mp (Cardinal.one_le_iff_ne_zero.mpr hne)
  have hh := (Module.length_le_of_injective f hf).trans_lt h
  rw [← Ring.ord_zero, Ring.ord_eq_addVal, addVal_zero] at hh
  exact lt_irrefl _ hh

private theorem addVal_prod (s : Finset I) (a : I → R) :
    addVal R (∏ i ∈ s, a i) = ∑ i ∈ s, addVal R (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, addVal_mul, ih]

/-- Smith normal form gives a parametrization of a sublattice in which the
valuation of the determinant is precisely the module length of the quotient. -/
theorem exists_clearing_endomorphism [Fintype I] [DecidableEq I] (b : Basis I R M)
    (P : Submodule R M) (hP : Module.length R (M ⧸ P) < ⊤) :
    ∃ f : M →ₗ[R] M, LinearMap.range f = P ∧
      addVal R (LinearMap.det f) = Module.length R (M ⧸ P) := by
  have : Module.Finite R M := Module.Finite.of_basis b
  have hr : finrank R P = finrank R M := by
    simpa [finrank_eq_zero_of_rank_eq_zero (rank_zero_of_length_lt_top hP)] using
      P.finrank_quotient_add_finrank
  let a := smithNormalFormCoeffs b hr
  let e := smithNormalFormTopBasis b hr
  let d := smithNormalFormBotBasis b hr
  let u : M ≃ₗ[R] P := e.equiv d (Equiv.refl I)
  let f := P.subtype.comp u.toLinearMap
  have hdiag : LinearMap.toMatrix e e f = Matrix.diagonal a := by
    have hfi (i : I) : f (e i) = a i • e i := by
      change (↑(e.equiv d (Equiv.refl I) (e i)) : M) = _
      rw [e.equiv_apply, Equiv.refl_apply]
      exact smithNormalFormBotBasis_def b hr i
    ext i j
    rw [LinearMap.toMatrix_apply, hfi, map_smul, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  refine ⟨f, ?_, ?_⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, P.range_subtype]
  · rw [← LinearMap.det_toMatrix e, hdiag, Matrix.det_diagonal, addVal_prod,
      (P.quotientEquivPiSpan b hr).length_eq, Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ => (Ring.ord_eq_addVal (a i)).symm

/-- Given any list, viewed as the linear map from its free coefficient
module, clear all its columns into `S` at a cost bounded by the original
colength, independently of the dimension of the target of evaluation. -/
theorem exists_clearing_matrix [Fintype I] [DecidableEq I] (S : Submodule R M)
    (hS : Module.length R (M ⧸ S) < ⊤) (f : (I → R) →ₗ[R] M) :
    ∃ A : Matrix I I R, A.det ≠ 0 ∧ addVal R A.det ≤ Module.length R (M ⧸ S) ∧
      ∀ i, f (A.col i) ∈ S := by
  have hc := length_comap_le S f
  obtain ⟨g, hg, hv⟩ := exists_clearing_endomorphism (Pi.basisFun R I) (S.comap f)
    (hc.trans_lt hS)
  refine ⟨LinearMap.toMatrix' g, ?_, ?_, ?_⟩
  · rw [LinearMap.det_toMatrix', Ne, ← addVal_eq_top_iff, hv]
    exact (hc.trans_lt hS).ne
  · rw [LinearMap.det_toMatrix', hv]
    exact hc
  · intro i
    change (LinearMap.toMatrix' g).col i ∈ S.comap f
    rw [← hg]
    exact ⟨Pi.single i 1, rfl⟩

end Colmez
