import ColmezArithmetic.GoodProject
import ColmezArithmetic.GoodDirections
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Specializing the primitive projection in arbitrary positive-order coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open MatrixCongruence MvPowerSeries Fixed Finset

variable {K σ τ : Type} [CommRing K] [Finite σ] [Finite τ] {H r s : ℕ}

/-- Formal substitution by elements of the augmentation ideal respects jets. -/
theorem jet_subst_congr {F G : MvPowerSeries τ K} {v : τ → MvPowerSeries σ K}
    (hv : ∀ i, (v i).constantCoeff = 0) (he : jet H F = jet H G) :
    jet H (F.subst v) = jet H (G.subst v) := by
  have ht : F.truncTotal (H + 1) = G.truncTotal (H + 1) := by
    ext d
    by_cases hd : d.degree < H + 1
    · rw [coeff_truncTotal _ hd, coeff_truncTotal _ hd]
      exact jet_eq_iff.mp he d (Nat.le_of_lt_succ hd)
    · simp only [coeff_truncTotal_eq_zero _ (not_lt.mp hd)]
  change Ideal.Quotient.mk _ (truncTotal (H + 1) (F.subst v)) =
    Ideal.Quotient.mk _ (truncTotal (H + 1) (G.subst v))
  rw [truncTotal_subst_eq_truncTotal_truncTotal_subst hv,
    truncTotal_subst_eq_truncTotal_truncTotal_subst (f := G) hv,ht]

variable {F : MvPowerSeries Bool K}

/-- At order H, reading off the coefficients on the ray needs at most H+1 terms. -/
theorem jet_balanced (hr : 0 < r) (hc : r.Coprime s) (hf : F.constantCoeff = 1) (H : ℕ) :
    jet H (balanced (slope r s) F) =
      jet H (∑ n ∈ range (H+1), monomial (multiples r s n)
        (PowerSeries.coeff n (project r s F))) := by
  apply jet_eq_iff.mpr
  intro d hd
  rw [map_sum]
  by_cases hw : slope r s d = 0
  · obtain ⟨n,rfl⟩ := eq_multiple hr hc hw
    have hn : n ≤ H := (Nat.le_mul_of_pos_left n hr).trans (by
      have h := (Finsupp.le_degree false (multiples r s n)).trans hd
      rwa [multiples_apply,bideg_false] at h)
    rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn)),
      coeff_monomial_same,project,coeff_slice]
    exact fun m _ hne => coeff_monomial_ne (fun he => hne (multiples_injective hr he).symm) _
  · rw [balanced_support _ hf hw]
    symm; apply sum_eq_zero; intro n _; apply coeff_monomial_ne; intro he; exact hw (by rw [he,slope_multiples])

/-- The specialization uses the actual substituted formal power series. -/
theorem jet_balanced_subst (hr : 0 < r) (hc : r.Coprime s) (hf : F.constantCoeff = 1)
    (H : ℕ) {v : Bool → MvPowerSeries σ K} (hv : ∀ i, (v i).constantCoeff = 0) :
    jet H ((balanced (slope r s) F).subst v) =
      evaluate H (fun n => jet H (C (PowerSeries.coeff n (project r s F))))
        (jet H (v false ^ r * v true ^ s)) := by
  rw [jet_subst_congr hv (jet_balanced hr hc hf H),
    ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hv), map_sum, map_sum, evaluate]
  apply sum_congr rfl
  intro n _
  rw [substAlgHom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_bool, multiples_apply,bideg_false,bideg_true, mul_comm (v true ^ _),
    pow_mul,pow_mul,← mul_pow,map_mul,map_pow]
  rfl

end Colmez.Local.Good
