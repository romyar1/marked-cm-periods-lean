import ColmezArithmetic.LocalCharges
import ColmezArithmetic.LocalSaving

/-!
# The determinant allowance at a good prime

The finite mass of the exits at a place is a lower bound for the full
exit mass used in the geometric Lie scale. The unmatched part of that
mass contributes nonnegatively. All target costs count columns.
-/

noncomputable section
namespace Colmez.Local

open New New.GL Finset Fintype Matrix

variable {I n m J : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype J] {κ : I → ℕ → ℕ} {p : ℕ} [hp : Fact p.Prime]
    {H a : ℕ}

/-- Restore the geometric scales at the input places. -/
def scaled (t : I → ℂ_[p]) (u : Lists I n m (valRingCp p)) : Lists I n m ℂ_[p] :=
  fun i h => t i • (u i h).map (valRingCp p).subtype

def changes (t : I → ℂ_[p]) (A : Changes I m (valRingCp p)) : Changes I m ℂ_[p] :=
  fun i h => t i • (A i h).map (valRingCp p).subtype

omit [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] [DecidableEq m] in
theorem scaled_act (t : I → ℂ_[p]) (y : I → n → ℕ → valRingCp p)
    (A : Changes I m (valRingCp p)) :
    act (initial m fun i x k => (y i x k : ℂ_[p])) (changes t A) =
      scaled t (act (initial m y) A) := by
  funext i h
  rw [act, changes, scaled, act, Matrix.mul_smul, Matrix.map_mul (f := (valRingCp p).subtype)]
  rfl

namespace ExitPlan

variable (P : ExitPlan I) {t : I → ℂ_[p]}

/-- This follows from the Lie scale of valuation 1/(p−1) − γᵢ
using just the finite subcollection of exits chosen for this test. -/
def ScaleBound (p : ℕ) [Fact p.Prime] (t : I → ℂ_[p]) : Prop :=
  ∀ i, (p : ℝ) ^ (mass p (P.exits i) - 1 / (p - 1 : ℝ)) ≤ ‖t i‖

omit [Fintype I] [DecidableEq I] in
theorem scaleBound_of_mass (γ : I → ℝ) (hγ : ∀ i, mass p (P.exits i) ≤ γ i)
    (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-(1 / (p - 1 : ℝ) - γ i))) : P.ScaleBound p t := by
  intro i
  rw [ht, neg_sub]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
    (by linarith [hγ i])

omit [DecidableEq m] in
theorem determinant (A : Changes I m (valRingCp p)) (ht : P.ScaleBound p t)
    (hm : 1 < card m) (ha : ∀ i ∈ P.marks, κ i 1 = a)
    (hA : ∀ i (h : Fin (card m)),
      (p : ℝ) ^ (-(mass p (P.discard i h) * h.val) - (P.requests i).card) ≤
        ‖((A i h).det : ℂ_[p])‖) :
    (p : ℝ) ^ (P.gain κ (card m) p a - boxes κ (card m) / (p - 1 : ℝ)) ≤
      ‖multiplier κ (changes t A)‖ := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [← P.charges κ (card m) p a hm ha]
  simp only [Real.rpow_sum_of_pos hp₀, multiplier, changes, norm_prod, norm_pow,
    Real.rpow_mul_natCast hp₀.le]
  gcongr with i _ h
  have he : ((A i h).map (valRingCp p).subtype).det = ((A i h).det : ℂ_[p]) :=
    (RingHom.map_det (valRingCp p).subtype _).symm
  rw [det_smul, Fintype.card_fin, he, norm_mul, norm_pow]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) (ht i) h.val)
    (hA i h) (by positivity) (by positivity))
  rw [← Real.rpow_mul_natCast hp₀.le, ← Real.rpow_add hp₀, P.credit_eq]
  apply le_of_eq
  congr 1
  ring

end ExitPlan
end Colmez.Local
