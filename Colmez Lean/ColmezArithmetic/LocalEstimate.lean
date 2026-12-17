import ColmezArithmetic.LocalFrame

/-!
# Local estimates on an entire family of Schur entries

The good-prime estimate uses the diagonal frame comparisons. The
independent ordinary estimate uses a ring of series stable under
invariant derivatives in Lie coordinates, as in the argument of
Axiom Math's New/Derivatives/Vacuum/JetIntegrality.lean.
-/

noncomputable section
namespace Colmez.Local

open New New.GL Finset Fintype MvPolynomial

variable {I n m J : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype J] {κ : I → ℕ → ℕ} {p : ℕ} [hp : Fact p.Prime]
    {H a : ℕ}

namespace ExitPlan

/-- The simultaneous estimate of §8, before passing to the integral
gauge. Neither the determinant bound nor integrality of the transformed
sections is an input. -/
theorem schur (P : ExitPlan I) (t : I → ℂ_[p]) (ht : P.ScaleBound p t)
    (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (F : J → MvPowerSeries (I × m × n) ℂ_[p]) (hℓ : boxes κ (card m) ≤ H)
    (hm : 1 < card m) (ha : ∀ i ∈ P.marks, κ i 1 = a)
    (hgeom : ∀ u : Lists I n m (valRingCp p), ∃ D : Frame P H u,
      ∀ j, D.Translated (pullback (scaled t u) (F j))) :
    ∀ (j : J) (r : WeylIndex m κ) (s : WeylIndex n κ),
      ‖schurJet κ (F j) r s‖ ≤ (p : ℝ) ^
        (↑(card I * card m ^ 3 : ℕ) * (1 + Real.logb p H) - P.gain κ (card m) p a) := by
  apply schur_saving hκ F hℓ
  intro y
  obtain ⟨A, hA, hu⟩ := P.directions m y
  refine ⟨changes t A, P.determinant A ht hm ha hA, ?_⟩
  obtain ⟨D, hD⟩ := hgeom (act (initial m y) A)
  intro j
  rw [scaled_act]
  exact D.integral_translated hu (hD j)

end ExitPlan

/-- A common ring of sections whose derivatives remain integral at
the origin. It need not consist of coefficientwise integral series. -/
structure DifferentialRing (σ : Type) (p : ℕ) [Fact p.Prime] where
  ring : Subring (MvPowerSeries σ ℂ_[p])
  origin : ∀ F ∈ ring, ‖F.constantCoeff‖ ≤ 1
  derivative : ∀ F ∈ ring, ∀ i, F.pderiv i ∈ ring

namespace DifferentialRing

theorem jet_le {σ : Type} (R : DifferentialRing σ p) {F : MvPowerSeries σ ℂ_[p]}
    (hF : F ∈ R.ring) (Q : MvPolynomial σ (valRingCp p)) :
    ‖jet ℂ_[p] (Q.map (valRingCp p).subtype) F‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on generalizing F with
  | C z =>
    have hz : ‖(valRingCp p).subtype z‖ ≤ 1 := z.property
    simpa [← MvPolynomial.monomial_zero', jet_monomial] using
      (mul_le_of_le_one_left (norm_nonneg _) hz).trans (R.origin F hF)
  | add A B ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha hF) (hb hF))
  | mul_X A x ha =>
    rw [map_mul, map_X, jet_mul_X]
    exact ha (R.derivative F hF x)

/-- Ordinary integrality gives no digit loss, at any prime. -/
theorem schur_le (R : DifferentialRing (I × m × n) p) {F : MvPowerSeries (I × m × n) ℂ_[p]}
    (hF : F ∈ R.ring) (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (r : WeylIndex m κ) (s : WeylIndex n κ) : ‖schurJet κ F r s‖ ≤ 1 := by
  let z (i : I) : Matrix m n (MvPolynomial (I × m × n) (valRingCp p)) :=
    Matrix.of fun d x => X (i, d, x)
  have he := R.jet_le hF (schur κ z r s)
  rw [map_schur hκ] at he
  simp only [z, Matrix.of_apply, map_X] at he
  exact he

end DifferentialRing
end Colmez.Local
