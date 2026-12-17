import ColmezArithmetic.TerminalColength
import Colmez.EvaluationTerminal

/-!
# The terminal cost over a possibly nondiscrete valuation ring

A single diagonal test and iteration give a matrix for any fixed
finite list. Its determinant divides the stated power of the prime.
The transpose occurs because the matrix acts on a list of columns.
-/
noncomputable section
open New Matrix Finset
open scoped Classical Matrix
namespace Colmez.Terminal
variable {R H I J : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [AddCommGroup H] [Module R H] [Fintype I] [Fintype J]

theorem weighted_steps (P Q : Submodule R H) (U : Module.End R H)
    (hU : ∀ z ∈ P, U z ∈ Q) (a : R) (w : I → J → ℕ) (j₀ : J)
    (u : I → Q →ₗ[R] R) (hh : ∀ z : Q, (∀ i, a ^ w i j₀ ∣ u i z) → (z : H) ∈ P)
    {t A x b f : ℕ} (ht : 0 < t) (hA : A ≤ f) (hx : x ≤ Fintype.card J)
    (hw : ∀ i, ∑ j, w i j = A * (x * b))
    (hsym : ∀ j, ∃ e : Equiv.Perm I, ∀ i, w i j = w (e i) j₀) :
    ColengthDvd Q (P.comap (U ^ t)) (a ^ (Fintype.card I * (2*t) * f * b)) := by
  have hd := sum_weight_degrees w j₀ _ hw hsym
  have hs : (∑ i, w i j₀) ≤ Fintype.card I * f * b := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos_iff.mpr ⟨j₀⟩)
    rw [hd]
    exact (Nat.mul_le_mul_left (Fintype.card I)
      (Nat.mul_le_mul hA (Nat.mul_le_mul_right b hx))).trans_eq (by ring)
  have h := colength_steps P Q (colength_test P Q a (fun i => w i j₀) u hh) U hU t
  rw [← pow_mul] at h
  exact h.of_dvd (pow_dvd_pow _ ((Nat.mul_le_mul hs (show t+1 ≤ 2*t by omega)).trans_eq (by ring)))

variable {r N : ℕ} [Fact N.Prime] (φ : R →+* PadicAlgCl N)

omit [IsDomain R] [ValuationRing R] in
theorem det_cost (hφ : ∀ u, ‖φ u‖ ≤ 1) {A : Matrix (Fin r) (Fin r) R}
    {e : ℕ} (h : A.det ∣ (N : R) ^ e) :
    Real.exp (-(e * Real.log N)) ≤ ‖(Aᵀ.map φ).det‖ := by
  obtain ⟨u,hu⟩ := h
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det,det_transpose,Real.exp_neg,Real.exp_nat_mul,
    Real.exp_log (Nat.cast_pos.mpr (Fact.out : N.Prime).pos)]
  have he := congrArg (fun a => ‖φ a‖) hu
  simp only [map_pow,map_natCast,norm_pow,map_mul,norm_mul] at he
  have hn : ‖(N : PadicAlgCl N)‖ = (N : ℝ)⁻¹ := by
    rw [← PadicAlgCl.valuation_coe,PadicAlgCl.valuation_p]
    simp
  rw [hn,inv_pow] at he
  exact he.le.trans (mul_le_of_le_one_right (norm_nonneg _) (hφ u))

omit [IsDomain R] [ValuationRing R] in
theorem clear_family {P Q : Submodule R H} {e : ℕ}
    (h : ColengthDvd Q P ((N : R) ^ e)) (hφ : ∀ u, ‖φ u‖ ≤ 1)
    (F : (Fin r → R) →ₗ[R] H) (hf : ∀ z, F z ∈ Q) :
    ∃ A : Matrix (Fin r) (Fin r) R, Real.exp (-(e * Real.log N)) ≤ ‖(Aᵀ.map φ).det‖ ∧
      ∀ i, F (A i) ∈ P := by
  obtain ⟨A,hd,hA⟩ := h r (fun k => F (Pi.single k 1)) (fun _ => hf _)
  refine ⟨A,det_cost φ hφ hd,fun i => ?_⟩
  have he : A i = ∑ k, A i k • (Pi.single k 1 : Fin r → R) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  simpa only [map_smul] using hA i

end Colmez.Terminal
