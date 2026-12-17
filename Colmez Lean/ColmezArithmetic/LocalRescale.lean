import ColmezArithmetic.LocalFamily
import Lib.Weil.CompactLift.ThetaKernelDefs

/-!
# Diagonal Lie rescaling at fixed primes

Schur homogeneity and the jet chain rule give the exact product of
the Lie scales, with multiplicities equal to the numbers of boxes
at the respective places. No interpolation or unit assumption on
the rescaling factors is used.
-/

noncomputable section
namespace Colmez.Local

open New New.GL Finset Fintype MvPolynomial Matrix

variable {I n m R : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing R] {κ : I → ℕ → ℕ} {p : ℕ} [hp : Fact p.Prime]
    {H B : ℕ}

def count (κ : I → ℕ → ℕ) (N : ℕ) (i : I) : ℕ := ∑ h ∈ range N, h * κ i h

theorem jet_rescale {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → R)
    (Q : MvPolynomial σ R) (F : MvPowerSeries σ R) :
    jet R Q (F.rescale t) = jet R (aeval (fun i => t i • X i) Q) F := by
  have he : (t • (MvPowerSeries.X : σ → MvPowerSeries σ R)) =
      fun x => linearSeries (Matrix.diagonal t x) := by
    funext x
    simp [linearSeries, diagonal_apply, ite_smul]
  have hl : linSubst (Matrix.diagonal t) = aeval (fun i => t i • X i) := by
    ext i
    simp [linSubst, diagonal_apply, ite_smul]
  rw [MvPowerSeries.rescale_eq_subst, he, jet_subst_linearSeries, hl]

theorem schur_rescale (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (t : I → R) (F : MvPowerSeries (I × m × n) R)
    (r : WeylIndex m κ) (s : WeylIndex n κ) :
    (∏ i, t i ^ count κ (card m) i) * schurJet κ F r s =
      schurJet κ (F.rescale fun x => t x.1) r s := by
  let Q : MvPolynomial (I × m × n) R :=
    schur κ (fun i => Matrix.of fun d x => X (i, d, x)) r s
  change _ * jet R Q F = jet R Q _
  rw [jet_rescale, show aeval (fun x : I × m × n => t x.1 • X x) Q =
      (∏ i, t i ^ count κ (card m) i) • Q from aeval_smul_X_schur hκ t r s,
    LinearMap.map_smul₂, smul_eq_mul]

theorem homogeneous_schur (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (r : WeylIndex m κ) (s : WeylIndex n κ) :
    (schur κ (fun i : I => Matrix.of fun (d : m) (x : n) => X (i, d, x)) r s :
      MvPolynomial (I × m × n) R).IsHomogeneous (boxes κ (card m)) := by
  apply isHomogeneous_iff_aeval_smul_X.mpr
  intro c _
  simpa only [boxes, prod_pow_eq_pow_sum] using aeval_smul_X_schur hκ (fun _ => c) r s

theorem ordinary_jet (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (F : MvPowerSeries (I × m × n) ℂ_[p])
    (hℓ : boxes κ (card m) ≤ H) (hB : Fintype.card (I × m × n) ≤ B)
    (hF : MatrixCongruence.IntegralThrough (valRingCp p) H F)
    (r : WeylIndex m κ) (s : WeylIndex n κ) :
    ‖schurJet κ F r s‖ ≤
      (p : ℝ) ^ (B * (1 + Real.logb p H) - boxes κ (card m) / (p - 1 : ℝ)) := by
  have he := integral_jet_le (homogeneous_schur (valRingCp p) hκ r s) hℓ hB (F := F)
    (fun d hd => hF d (hd.trans_le hℓ))
  rw [map_schur hκ] at he
  simp only [Matrix.of_apply, map_X] at he
  exact he

/-- The only analytic input is integrality on the rescaled disc
through degree H. -/
theorem fixed_jet (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (t : I → ℂ_[p]) (F : MvPowerSeries (I × m × n) ℂ_[p])
    (hℓ : boxes κ (card m) ≤ H) (hB : Fintype.card (I × m × n) ≤ B)
    (hF : MatrixCongruence.IntegralThrough (valRingCp p) H (F.rescale fun x => t x.1))
    (r : WeylIndex m κ) (s : WeylIndex n κ) :
    ‖(∏ i, t i ^ count κ (card m) i) * schurJet κ F r s‖ ≤
      (p : ℝ) ^ (B * (1 + Real.logb p H) - boxes κ (card m) / (p - 1 : ℝ)) := by
  rw [schur_rescale hκ]
  exact ordinary_jet hκ _ hℓ hB hF r s

end Colmez.Local
