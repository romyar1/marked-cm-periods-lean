import ColmezArithmetic.ArchClasses
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dimension of the one-row source in §7

Evaluation at class representatives is injective. At each marked
infinite place the Weyl basis has the cardinality of the monomials of
degree a, and at each other place it has cardinality one. We keep the
actual level character and determinant twists arbitrary.
-/

noncomputable section

namespace Colmez.Arch

open NumberField New New.Space Fintype Finset Module Real

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

theorem card_one_row (hn : 1 < Fintype.card n) {a : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i > 0, i < Fintype.card n → k i = if i = 1 then a else 0) :
    Fintype.card (BasisTableau n (Fintype.card n) k) = (Fintype.card n + a - 1).choose a := by
  obtain ⟨e, _⟩ := exists_equiv_schur_one_row_eq_symPowMatrix (Equiv.refl n) hn hk
  have h : Fintype.card (BasisTableau n (Fintype.card n) k) =
      Fintype.card (Monomials n a) :=
    Fintype.card_congr ((Equiv.piUnique _).symm.trans e)
  rw [h]
  simp [card_finsuppAntidiag_nat_eq_choose]

/-- The exact symmetric-power factor, once per long mark. -/
theorem card_source_weight (hn : 1 < Fintype.card n) (a : ℕ) (marks : Finset I)
    {κ : I → ℕ → ℕ}
    (hk : ∀ w i, 0 < i → i < Fintype.card n →
      κ w i = if i = 1 then (if w ∈ marks then a else 0) else 0) :
    Fintype.card (WeylIndex n κ) = ((Fintype.card n + a - 1).choose a) ^ marks.card := by
  unfold WeylIndex WeylIndexFamily
  rw [Fintype.card_pi]
  have h (w : I) : Fintype.card (BasisTableau n (Fintype.card n) (κ w)) =
      if w ∈ marks then (Fintype.card n + a - 1).choose a else 1 := by
    rw [card_one_row hn (hk w)]
    split <;> simp
  simp only [rankAt, h]
  rw [← Finset.prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

variable {E : Type} [Field E] [CMType E] {K : Subgroup (Gf E n)}

/-- This applies also when a character or class stabilizer makes some
coordinates vanish. Evaluation need only be injective. -/
theorem finrank_level_le [Finite (StdClasses K)]
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) (χ : K →* ℂ) :
    finrank ℂ (levelSpace (algFormRep κ e) K χ) ≤
      Nat.card (StdClasses K) * Fintype.card (WeylIndex n κ) := by
  let := Fintype.ofFinite (StdClasses K)
  let F : levelSpace (algFormRep κ e) K χ →ₗ[ℂ] StdClasses K → WeylIndex n κ → ℂ :=
    evalClassReps (stdSpace E n).embFin (weightRep κ e (stdSpace E n)) χ Quot.out
  have hi : Function.Injective F := evalClassReps_injective Quot.out_eq
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans_eq ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_pi, Nat.card_eq_fintype_card]

/-- The logarithmic cost of the residue code and the level index. -/
def classCost (f r N G : ℕ) : ℝ :=
  (4 * f * r ^ 2 : ℕ) * log (1 + 2 * (Frame.radius f r N : ℝ)) +
    (2 * f * r ^ 2 : ℕ) * log G

/-- The actual cardinal, so this can be used in a product over the
intermediate groups with different ranks. -/
theorem class_count_exp {N G : ℕ} [NeZero N] [NeZero G]
    (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (hK : principalLevel n (G : 𝓞 E) ≤ K) :
    (Nat.card (StdClasses K) : ℝ) ≤ exp (classCost (Core.numInfPlaces E) (Fintype.card n) N G) := by
  rw [classCost, exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
    exp_log (Nat.cast_pos.mpr (NeZero.pos G))]
  exact_mod_cast level_classes_le hN hK

/-- The cost charged for stacking source evaluations in the determinant. -/
def sourceCost (f r N G a A : ℕ) : ℝ :=
  classCost f r N G + (r * A : ℕ) * log (r + (a : ℝ))

/-- A stack of at most the source dimension costs only the logarithm
of the class count and the symmetric-power dimension. -/
theorem source_stack_exp [Finite (StdClasses K)]
    {N G : ℕ} [NeZero N] [NeZero G]
    (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (hK : principalLevel n (G : 𝓞 E) ≤ K)
    (hn : 1 < Fintype.card n) {a : ℕ} {marks : Finset (InfinitePlace E)}
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {χ : K →* ℂ}
    (hk : ∀ w i, 0 < i → i < Fintype.card n →
      κ w i = if i = 1 then (if w ∈ marks then a else 0) else 0)
    {P : Type*} [Fintype P]
    (hp : Fintype.card P ≤ finrank ℂ (levelSpace (algFormRep κ e) K χ)) :
    (Fintype.card P : ℝ) ≤
      exp (sourceCost (Core.numInfPlaces E) (Fintype.card n) N G a marks.card) := by
  have h := hp.trans (finrank_level_le κ e χ)
  rw [card_source_weight hn a marks hk] at h
  have hb : (Fintype.card n + a - 1).choose a ≤ (Fintype.card n + a) ^ Fintype.card n := by
    apply (Nat.choose_le_choose a (Nat.sub_le _ 1)).trans
    rw [← Nat.choose_symm_add]
    exact Nat.choose_le_pow _ _
  have hpos : 0 < (Fintype.card n : ℝ) + a := by
    exact_mod_cast (show 0 < Fintype.card n + a by omega)
  rw [sourceCost, exp_add, exp_nat_mul, exp_log hpos, pow_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (class_count_exp hN hK) (by positivity))
  exact_mod_cast h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb marks.card))

/-- In a composition, class indices vary independently with the edge. -/
theorem class_tuple_exp {J : Type} [Fintype J] [DecidableEq J]
    {m : J → Type} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (L : ∀ j, Subgroup (Gf E (m j))) [∀ j, Fintype (StdClasses (L j))]
    {N G : ℕ} [NeZero N] [NeZero G] (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (hL : ∀ j, principalLevel (m j) (G : 𝓞 E) ≤ L j) :
    (Fintype.card (∀ j, StdClasses (L j)) : ℝ) ≤
      exp (∑ j, classCost (Core.numInfPlaces E) (Fintype.card (m j)) N G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.exp_sum]
  gcongr with j
  rw [← Nat.card_eq_fintype_card]
  exact class_count_exp hN (hL j)

end Colmez.Arch
