import ColmezArithmetic.LocalAlternation
import Colmez.MatrixPivot

/-!
# Simultaneous target pivots and source scales

The finite sets of exits may include high-degree exits retained for the
saving. Each kept exit contributes one request at its target. A marked
source is never a target, so its original height-one vector survives.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype Matrix

variable {I n m : Type} [DecidableEq I] [Fintype n] [Fintype m]
    {p : ℕ} [hp : Fact p.Prime]

/-- The exit sets cover all obstructions visible in the jet and all
kept exits, even when the latter are above the truncation degree. -/
structure ExitPlan (I : Type) where
  marks : Finset I
  S : Finset ℕ
  target : I → ℕ → I
  exits : I → Finset ℕ
  included : ∀ i ∈ marks, S ⊆ exits i
  separated : ∀ i ∈ marks, ∀ l ∈ S, target i l ∉ marks

namespace ExitPlan

variable (P : ExitPlan I)

def requests (j : I) : Finset (I × ℕ) :=
  (P.marks ×ˢ P.S).filter fun e => P.target e.1 e.2 = j

def discard (i : I) (h : ℕ) : Finset ℕ :=
  if i ∈ P.marks ∧ h = 1 then P.exits i \ P.S else P.exits i

theorem requests_empty {i : I} (hi : i ∈ P.marks) : P.requests i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hmem, rfl⟩ := mem_filter.mp he
  exact P.separated _ (mem_product.mp hmem).1 _ (mem_product.mp hmem).2 hi

/-- Solve the target congruences simultaneously for every height.
Empty lists have determinant one and carry no direction. -/
theorem pivots (p : ℕ) (m : Type) [Fintype m] {R : Type} [CommRing R] [PreValuationRing R]
    (y : I → n → ℕ → R) :
    ∃ T : Changes I m R,
      (∀ i ∈ P.marks, ∀ h, T i h = 1) ∧
      (∀ i h, (T i h).det = (p : R) ^ (if h.val = 0 then 0 else (P.requests i).card)) ∧
      (∀ i ∈ P.marks, ∀ l ∈ P.S, ∀ h b,
        (p : R) ∣ ∑ a, y i a 0 ^ p ^ l *
          (initial m y (P.target i l) h * T (P.target i l) h) a b) := by
  have aux (i : I) (h : Fin (card m)) :
      ∃ T : Matrix (Fin h) (Fin h) R,
        (i ∈ P.marks → T = 1) ∧
        T.det = (p : R) ^ (if h.val = 0 then 0 else (P.requests i).card) ∧
        ∀ e ∈ P.requests i, ∀ b, (p : R) ∣ ∑ a, y e.1 a 0 ^ p ^ e.2 *
          (initial m y i h * T) a b := by
    by_cases hz : h.val = 0
    · refine ⟨1, fun _ => rfl, by simp [hz], ?_⟩
      intro e he b
      exact False.elim ((Nat.not_lt_zero b.val) (hz ▸ b.isLt))
    by_cases hi : i ∈ P.marks
    · exact ⟨1, by simp [P.requests_empty hi]⟩
    have : Nonempty (Fin h) := ⟨⟨0, Nat.pos_of_ne_zero hz⟩⟩
    obtain ⟨T, hT, hdiv⟩ := MatrixPivot.impose_on_columns p (P.requests i) Prod.snd
      (fun e a => y e.1 a 0) (initial m y i h)
    exact ⟨T, fun h => (hi h).elim, by simp [hz, hT], hdiv⟩
  choose T hT using aux
  refine ⟨T, fun i hi h => (hT i h).1 hi, fun i h => (hT i h).2.1, ?_⟩
  intro i hi l hl h b
  exact (hT (P.target i l) h).2.2 (i,l) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hl⟩, rfl⟩) b

end ExitPlan

def mass (p : ℕ) (S : Finset ℕ) : ℝ := ∑ l ∈ S, (p : ℝ)⁻¹ ^ l

/-- A product of actual roots in the valuation ring realizes the
sum of exit weights, with full divisibility by p after Frobenius. -/
theorem source_scale (p : ℕ) [hp : Fact p.Prime] (S : Finset ℕ) :
    ∃ r : valRingCp p, ‖(r : ℂ_[p])‖ = (p : ℝ) ^ (-mass p S) ∧
      ∀ l ∈ S, (p : valRingCp p) ∣ r ^ p ^ l := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have aux (l : ℕ) : ∃ z : valRingCp p,
      z ^ p ^ l = (p : valRingCp p) ∧ ‖(z : ℂ_[p])‖ = (p : ℝ) ^ (-((p : ℝ)⁻¹ ^ l)) := by
    have hn := pow_pos hp.out.pos l
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hn
    have he : ‖z‖ = (p : ℝ) ^ (-((p : ℝ)⁻¹ ^ l)) := by
      apply pow_left_inj₀ (norm_nonneg _) (by positivity) hn.ne' |>.mp
      rw [← norm_pow, hz, norm_p_eq_inv, ← Real.rpow_mul_natCast hp₀.le, Nat.cast_pow,
        neg_mul, inv_pow, inv_mul_cancel₀ (by positivity), Real.rpow_neg_one]
    refine ⟨⟨z, ?_⟩, Subtype.ext ?_, he⟩
    · rw [mem_valRingCp, he]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le)
        (neg_nonpos.mpr (by positivity))
    · simpa using hz
  choose z hz using aux
  refine ⟨∏ l ∈ S, z l, ?_, fun l hl => ?_⟩
  · change ‖(valRingCp p).subtype (∏ l ∈ S, z l)‖ = _
    rw [map_prod, norm_prod]
    simp only [Subring.subtype_apply, fun l => (hz l).2,
      ← Real.rpow_sum_of_pos hp₀, sum_neg_distrib, mass]
  · rw [← (hz l).1]
    exact pow_dvd_pow_of_dvd (dvd_prod_of_mem z hl) _

end Colmez.Local
