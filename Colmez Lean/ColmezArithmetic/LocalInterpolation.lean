import Lib.General.Algebra.AbsIntegrallyClosed
import Lib.General.Algebra.IntegralPowerSeries

/-!
# Simultaneous integral interpolation for §8

For a finite family of coefficient rows on a single integral polynomial
basis, one point suffices for *every* row. We normalize each nonzero
row separately, then avoid the zero set of the product over the residue
field. This strengthens the one-entry argument of Axiom Math,
`New.Derivatives.Divisibility.Count` at c578e9b1, lines 1627–1662.
-/

noncomputable section
namespace Colmez.Local

open New MvPolynomial Finset IsLocalRing

variable {p : ℕ} [Fact p.Prime] {J σ ι : Type} [Fintype J] [Fintype ι]

/-- A single integral point avoids a finite union of proper reduction
loci. The set of polynomial variables need not be finite. -/
theorem simultaneous_units (Q : J → MvPolynomial σ (valRingCp p))
    (hQ : ∀ j, (Q j).map (residue (valRingCp p)) ≠ 0) :
    ∃ y : σ → valRingCp p, ∀ j, IsUnit (eval y (Q j)) := by
  have : IsAlgClosed (ResidueField (valRingCp p)) :=
    ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).of_surjective
      residue_surjective).isAlgClosed
  let R := residue (valRingCp p)
  have hprod : (∏ j, (Q j).map R) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hQ j
  obtain ⟨x, hx⟩ : ∃ x : σ → ResidueField (valRingCp p),
      eval x (∏ j, (Q j).map R) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun x => by rw [h, map_zero])
  obtain ⟨y, hy⟩ := residue_surjective.comp_left x
  rw [← hy, map_prod] at hx
  refine ⟨y, fun j => ?_⟩
  rw [← residue_ne_zero_iff_isUnit, map_eval]
  exact prod_ne_zero_iff.mp hx j (mem_univ j)

/-- A primitive row polynomial. Evaluation at every point where its
reduction is nonzero preserves the maximum norm of the coefficients. -/
theorem primitive_row (b : ι → MvPolynomial σ (valRingCp p))
    (hb : LinearIndependent (ResidueField (valRingCp p))
      fun i => (b i).map (residue (valRingCp p))) (a : ι → ℂ_[p]) :
    ∃ Q : MvPolynomial σ (valRingCp p), Q.map (residue (valRingCp p)) ≠ 0 ∧
      ∀ y : σ → valRingCp p, IsUnit (eval y Q) →
        ∀ i, ‖a i‖ ≤ ‖∑ k, a k * (eval y (b k) : valRingCp p)‖ := by
  by_cases hz : ∀ i, a i = 0
  · refine ⟨1, by simp, fun _ _ i => ?_⟩
    rw [hz, norm_zero]
    exact norm_nonneg _
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun t => ‖a t‖
  have hmax : a j ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le (hj i))
  let u (k : ι) : valRingCp p := ⟨a k / a j, by
    rw [mem_valRingCp, norm_div]
    exact (div_le_one (norm_pos_iff.mpr hmax)).mpr (hj k)⟩
  let Q := ∑ k, u k • b k
  have hu : u j = 1 := Subtype.ext (div_self hmax)
  have hQ : Q.map (residue (valRingCp p)) ≠ 0 := by
    intro h
    have hlin := Fintype.linearIndependent_iff.mp hb
      (fun k => residue (valRingCp p) (u k)) (by
        simpa only [Q, map_sum, smul_eq_C_mul, map_mul, map_C] using h) j
    simp [hu] at hlin
  refine ⟨Q, hQ, fun y hy i => (hj i).trans_eq ?_⟩
  have he : a j * (eval y Q : valRingCp p) = ∑ k, a k * (eval y (b k) : valRingCp p) := by
    simp [Q, u, mul_sum, smul_eval, ← mul_assoc, mul_div_cancel₀ _ hmax]
  rw [← he, norm_mul, isUnit_integer_iff_norm_eq_one.mp hy, mul_one]

/-- All entries of every row are bounded at the same auxiliary matrix.
There is no denominator from polarization. -/
theorem interpolate (b : ι → MvPolynomial σ (valRingCp p))
    (hb : LinearIndependent (ResidueField (valRingCp p))
      fun i => (b i).map (residue (valRingCp p))) (a : J → ι → ℂ_[p]) :
    ∃ y : σ → valRingCp p, ∀ j i, ‖a j i‖ ≤ ‖∑ k, a j k * (eval y (b k) : valRingCp p)‖ := by
  choose Q hQ h using fun j => primitive_row b hb (a j)
  obtain ⟨y, hy⟩ := simultaneous_units Q hQ
  exact ⟨y, fun j => h j y (hy j)⟩

end Colmez.Local
