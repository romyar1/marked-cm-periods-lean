/-
The inverse derivative and covolume calculation below adapts
Axiom Math's Lib/CM/Colmez/PeriodDatumExists.lean, lines 164–177,
revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
We retain the given exponential and lattice, and diagonalize the
period matrix using the full integral CM action.
-/
import ColmezArithmetic.DiagonalChart
import Lib.CM.Colmez.HodgeDualPair

/-!
# Diagonal periods of a specified complex uniformization

The matrix of inverse derivatives must be diagonal in an eigenchart,
since it commutes with a family separating the coordinates. Keeping
the prescribed kernel is necessary for the comparison with the dual.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}

structure CMExponential (A : Over (Spec (of (𝓞 L)))) [AddObj A] [ModuleObj (𝓞 E) A]
    (e : Fin n → E →ₐ[ℚ] L) (σ : L →+* ℂ) (Λ : Submodule ℤ (Fin n → ℂ)) where
  u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)
  [lattice : IsFullRankLattice Λ]
  ker : ∀ w, u w = 0 ↔ w ∈ Λ
  surj : Function.Surjective u
  hol : ∀ w, HolomorphicAt (fun v => (u v).left) w
  immersion : IsHolomorphicImmersionAt (fun v => (u v).left) 0
  universal : ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A)),
    HolomorphicAt (fun v => (γ v).left) 0 → ∃ F : W →L[ℂ] (Fin n → ℂ), ∀ v, u (F v) = γ v
  action : ∀ (a : 𝓞 E) v, u ((Matrix.diagonal fun i => σ (e i a)).mulVec v) = a • u v

variable {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ Λ) {V : A.left.Opens} {z : Fin n → Γ(A.left, V)}

include U in
theorem CMExponential.complexType : ComplexType A e :=
  ⟨σ,U.u,U.immersion,U.action⟩

set_option maxHeartbeats 1200000 in
theorem CMExponential.periods (hi : Function.Injective e)
    (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a)) :
    ∃ (t : Fin n → ℂ) (κ : ℝ), (∀ i, t i ≠ 0) ∧ 0 < κ ∧
      IsPeriodDatumOn A z σ U.u Λ (Matrix.diagonal t) κ := by
  let := U.lattice
  obtain ⟨D,hD,hvol⟩ := exists_fundamentalDomain Λ
  obtain ⟨κ,hκ,hpow⟩ := exists_pow_eq_pi_pow_div_volume hD hvol
  let J := LinearEquiv.ofInjectiveEndo (chartDeriv z σ U.u)
    (chartDeriv_injective hz σ U.u U.immersion)
  let P := LinearMap.toMatrix' J.symm.toLinearMap
  have hdet : P.det ≠ 0 := by
    have hr : P * LinearMap.toMatrix' J.toLinearMap = 1 := by
      unfold P
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    exact Matrix.det_ne_zero_of_right_inverse hr
  have hder (w : Fin n → ℂ) (i : Fin n) :
      fderiv ℂ (fun v => PointFn.ofSection (z i) (of ℂ) (U.u v).left) 0 (P.mulVec w) = w i := by
    rw [← chartDeriv_apply, show P.mulVec w = J.symm w from LinearMap.toMatrix'_mulVec _ _]
    exact congrFun (J.apply_symm_apply w) i
  let t := fun i => P i i
  have he : P = Matrix.diagonal t := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ hij]
    refine eq_zero_of_equivariant_diagonal hz σ U.u (U.hol 0) hdet hder
      (fun a i => σ (e i a)) ?_ U.action ?_
    · intro a
      ext r s
      by_cases hrs : r = s <;> simp [Matrix.map_apply,hrs]
    · obtain ⟨a,ha⟩ := labels_separate hi i j hij
      exact ⟨a,σ.injective.ne ha⟩
  rw [he,Matrix.det_diagonal] at hdet
  rw [he] at hder
  exact ⟨t,κ,fun i => (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ _),hκ,
    D,U.ker,U.surj,U.hol,hD,hpow,hder,inferInstance,U.universal⟩

end Colmez
