import Colmez.Evaluation
import Colmez.EvaluationLattice
import Colmez.ThinUltra

/-!
# Section 11.1. The finite-place determinant estimate

The embedding on the first list is obtained by composing on the right
with the chosen conjugation. At the terminal prime we clear the two
lists independently, before taking the mixed determinant.
-/

noncomputable section

namespace Colmez

open Matrix IsDiscreteValuationRing
open scoped Matrix

variable {K F J I : Type*} [Field K] [NormedField F] [Fintype J] [Fintype I] [DecidableEq I]

/-- The two factors at a finite place, before imposing any integrality. -/
theorem evaluationDet_at_finite (c : K →+* K) (G : Matrix J J K) (V : Matrix J I K)
    (σ : K →+* F) : σ (evaluationDet c G V) =
      ((V.map (σ.comp c))ᵀ * G.map σ * V.map σ).det := by
  rw [evaluationDet, RingHom.map_det]
  change (((V.map c)ᵀ * G * V).map σ).det = _
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

variable [IsUltrametricDist F]

/-- Integral pairing incurs no target dimension factor. -/
theorem ultra_mixed_det_le (G : Matrix J J F) (U V : Matrix J I F) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : ∀ i j, ‖G i j‖ ≤ 1)
    (hU : ∀ i j, ‖U i j‖ ≤ a) (hV : ∀ i j, ‖V i j‖ ≤ b) :
    ‖(Uᵀ * G * V).det‖ ≤ (a * b) ^ Fintype.card I := by
  rw [Matrix.mul_assoc]
  have hGV (i : J) (j : I) : ‖(G * V) i j‖ ≤ b := by
    simpa only [one_mul] using!
      ultra_mulVec_le G (V.col j) zero_le_one hb hG (fun k => hV k j) i
  suffices ‖(Uᵀ * (G * V)).det‖ ≤ ∏ _ : I, a * b by simpa using this
  exact ultra_norm_det_le _ _ (fun _ => mul_nonneg ha hb) fun i j =>
    ultra_mulVec_le Uᵀ ((G * V).col j) ha hb (fun k l => hU l k) (fun k => hGV k j) i

/-- Away from the terminal prime each list has its own lower valuation
bound. The logarithmic weights `a,b` include the factor `log p`. -/
theorem finite_log_evaluationDet_le (c : K →+* K) (G : Matrix J J K) (V : Matrix J I K)
    (σ : K →+* F) (hD : evaluationDet c G V ≠ 0) (hG : ∀ i j, ‖σ (G i j)‖ ≤ 1)
    {a b : ℝ} (hU : ∀ i j, ‖σ (c (V i j))‖ ≤ Real.exp (-a))
    (hV : ∀ i j, ‖σ (V i j)‖ ≤ Real.exp (-b)) :
    Real.log ‖σ (evaluationDet c G V)‖ ≤ -(Fintype.card I * (a + b)) := by
  have hn : 0 < ‖σ (evaluationDet c G V)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hD)
  rw [Real.log_le_iff_le_exp hn, evaluationDet_at_finite, ← mul_neg, neg_add,
    Real.exp_nat_mul, Real.exp_add]
  exact ultra_mixed_det_le _ _ _ (Real.exp_nonneg _) (Real.exp_nonneg _) hG hU hV

section Clearing

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup M] [Module R M]

omit [Fintype J] [IsUltrametricDist F] in
/-- At a finite place the absolute value of a clearing determinant is
bounded below by the cost of the source lattice. Here `δ` is the negative
logarithm of the absolute value of a uniformizer. -/
theorem clear_evaluation_columns (φ : R →+* F) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ x : R, x ≠ 0 → ‖φ x‖ = Real.exp (-((addVal R x).toNat : ℝ) * δ))
    (S : Submodule R M) (hs : Module.length R (M ⧸ S) < ⊤) (f : (I → R) →ₗ[R] M)
    (U : Matrix J I F) {b : ℝ}
    (hu : ∀ x, f x ∈ S → ∀ i, ‖(U *ᵥ (φ ∘ x)) i‖ ≤ Real.exp b) :
    ∃ A : Matrix I I F, Real.exp (-((Module.length R (M ⧸ S)).toNat : ℝ) * δ) ≤ ‖A.det‖ ∧
      ∀ i j, ‖(U * A) i j‖ ≤ Real.exp b := by
  obtain ⟨A, hA, hv, ha⟩ := exists_clearing_matrix S hs f
  refine ⟨A.map φ, ?_, fun i j => hu (A.col j) (ha j) i⟩
  change _ ≤ ‖(φ.mapMatrix A).det‖
  rw [← RingHom.map_det, hφ _ hA, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr
    (ENat.toNat_le_toNat hv hs.ne))) hδ

/-- Determinant accounting with two independent clearing matrices.
The loss is the *sum* of the two colength costs, not that sum times the
number of columns. -/
theorem cleared_mixed_log_le (G : Matrix J J F) (U V : Matrix J I F)
    (hD : (Uᵀ * G * V).det ≠ 0) (hG : ∀ i j, ‖G i j‖ ≤ 1)
    {a b c d : ℝ} (A B : Matrix I I F) (hA : Real.exp (-c) ≤ ‖A.det‖)
    (hB : Real.exp (-d) ≤ ‖B.det‖) (hU : ∀ i j, ‖(U * A) i j‖ ≤ Real.exp a)
    (hV : ∀ i j, ‖(V * B) i j‖ ≤ Real.exp b) :
    Real.log ‖(Uᵀ * G * V).det‖ ≤ Fintype.card I * (a + b) + c + d := by
  have heq : (U * A)ᵀ * G * (V * B) = Aᵀ * (Uᵀ * G * V) * B := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have h := ultra_mixed_det_le G (U * A) (V * B) (Real.exp_nonneg _) (Real.exp_nonneg _)
    hG hU hV
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    norm_mul, norm_mul, ← Real.exp_add, ← Real.exp_nat_mul] at h
  have h' : Real.exp (-c) * ‖(Uᵀ * G * V).det‖ * Real.exp (-d) ≤
      Real.exp (Fintype.card I * (a + b)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB
      (Real.exp_nonneg _) (by positivity)).trans h
  have hn := norm_pos_iff.mpr hD
  have hlog := (Real.log_le_iff_le_exp (by positivity)).mpr h'
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp, Real.log_exp] at hlog
  linarith

/-- The two-sided terminal estimate, using a single source sublattice.
The maps `f` and `g` encode the two lists in that lattice. Each costs at
most its colength times the logarithmic size of the uniformizer. -/
theorem terminal_evaluationDet_le (c : K →+* K) (G : Matrix J J K) (V : Matrix J I K)
    (σ : K →+* F) (hD : evaluationDet c G V ≠ 0) (hG : ∀ i j, ‖σ (G i j)‖ ≤ 1)
    (φ : R →+* F) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ x : R, x ≠ 0 → ‖φ x‖ = Real.exp (-((addVal R x).toNat : ℝ) * δ))
    (S : Submodule R M) (hs : Module.length R (M ⧸ S) < ⊤) (f g : (I → R) →ₗ[R] M)
    {b : ℝ}
    (hu : ∀ x, f x ∈ S → ∀ i, ‖(V.map (σ.comp c) *ᵥ (φ ∘ x)) i‖ ≤ Real.exp (2 * b))
    (hv : ∀ x, g x ∈ S → ∀ i, ‖(V.map σ *ᵥ (φ ∘ x)) i‖ ≤ Real.exp (2 * b)) :
    Real.log ‖σ (evaluationDet c G V)‖ ≤
      4 * Fintype.card I * b + 2 * ((Module.length R (M ⧸ S)).toNat : ℝ) * δ := by
  obtain ⟨A, hA, hU⟩ := clear_evaluation_columns φ hδ hφ S hs f _ hu
  obtain ⟨B, hB, hV⟩ := clear_evaluation_columns φ hδ hφ S hs g _ hv
  rw [neg_mul] at hA hB
  have hd := (map_ne_zero_iff σ σ.injective).mpr hD
  rw [evaluationDet_at_finite] at hd ⊢
  apply (cleared_mixed_log_le _ _ _ hd hG A B hA hB hU hV).trans
  exact le_of_eq (by ring)

end Clearing

/-- The per-column loss is at most eight times `m f b log N` when the
rank is at least half the source dimension. -/
theorem terminal_loss_per_column {D r b cost value : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hd : D ≤ 2 * r) (hc : cost ≤ D * b) (h : value ≤ 4 * r * b + 2 * cost) :
    value / r ≤ 8 * b := by
  rw [div_le_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hd hb]

end Colmez
