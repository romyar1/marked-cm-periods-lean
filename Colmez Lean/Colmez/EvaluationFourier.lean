import Colmez.ThinUltra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Padics.Complex

/-!
# Section 10.3. The Fourier cost of the last-column datum

The residue ring is a product of fields. A character nontrivial on each
factor separates nonzero columns by the dot pairing. Fourier inversion
then gives the cost of each direct lift in a nonarchimedean gauge.
-/

noncomputable section

namespace Colmez

open Matrix
open scoped Matrix

variable {k F P I X : Type*} [Field k] [Fintype k] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [NormedField F] [CharZero F]

/-- Orthogonality for the product of the split residue fields. -/
theorem column_character_sum_zero (ψ : AddChar (P → k) F)
    (hψ : ∀ p, ∃ t, ψ (Pi.single p t) ≠ 1) (z : I → P → k) (hz : z ≠ 0) :
    ∑ y : I → P → k, ψ (y ⬝ᵥ z) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hi
  change z i p ≠ 0 at hp
  obtain ⟨t, ht⟩ := hψ p
  let y₀ : I → P → k := Pi.single i (Pi.single p (t / z i p))
  have hy : y₀ ⬝ᵥ z = Pi.single p t := by
    unfold y₀
    rw [single_dotProduct]
    funext j
    by_cases h : j = p
    · subst j
      simp [hp]
    · simp [Pi.single_eq_of_ne h]
  let χ : AddChar (I → P → k) F :=
    ⟨fun y => ψ (y ⬝ᵥ z), by simp, fun x y => by rw [add_dotProduct, ψ.map_add_eq_mul]⟩
  change (∑ y, χ y) = 0
  rw [AddChar.sum_eq_zero_iff_ne_zero]
  intro h
  exact ht (by rw [← hy]; exact DFunLike.congr_fun h y₀)

variable [DecidableEq k]

/-- Last-column indicator on the integral locus, extended by zero
elsewhere. The map `c` may be defined arbitrarily off that locus. -/
def columnDatum (F : Type*) [NormedField F] (locus : Set X) [DecidablePred (· ∈ locus)]
    (c : X → I → P → k) (e : I → P → k) (x : X) : F :=
  if x ∈ locus ∧ c x = e then 1 else 0

/-- A Fourier mode on the same integral locus. -/
def columnMode (ψ : AddChar (P → k) F) (locus : Set X) [DecidablePred (· ∈ locus)]
    (c : X → I → P → k) (y : I → P → k) (x : X) : F :=
  if x ∈ locus then ψ (y ⬝ᵥ c x) else 0

/-- Fourier inversion, including the normalizing factor and the phase at
the last basis vector. -/
theorem column_fourier (ψ : AddChar (P → k) F) (hψ : ∀ p, ∃ t, ψ (Pi.single p t) ≠ 1)
    (locus : Set X) [DecidablePred (· ∈ locus)] (c : X → I → P → k) (e : I → P → k) :
    columnDatum F locus c e = ((Fintype.card k : F) ^ (Fintype.card P * Fintype.card I))⁻¹ •
      ∑ y : I → P → k, ψ (-(y ⬝ᵥ e)) • columnMode ψ locus c y := by
  funext x
  by_cases hx : x ∈ locus
  · have heq (y : I → P → k) :
        ψ (-(y ⬝ᵥ e)) * ψ (y ⬝ᵥ c x) = ψ (y ⬝ᵥ (c x - e)) := by
      rw [← ψ.map_add_eq_mul, dotProduct_sub, sub_eq_add_neg, add_comm]
    simp only [columnDatum, columnMode, hx, true_and, Pi.smul_apply, Finset.sum_apply,
      ↓reduceIte, smul_eq_mul, heq]
    by_cases he : c x = e
    · have hn : (Fintype.card k : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [he, pow_mul, hn]
    · rw [column_character_sum_zero ψ hψ _ (sub_ne_zero.mpr he)]
      simp [he]
  · simp [columnDatum, columnMode, hx, Finset.sum_apply]

/-- If every translated vacuum gives an integral entry, Fourier inversion
loses at most the reciprocal norm of the cardinality of the column space.
The estimate holds entry by entry for any linear lift. -/
theorem column_lift_norm_le [IsUltrametricDist F]
    (ψ : AddChar (P → k) F) (hψ : ∀ p, ∃ t, ψ (Pi.single p t) ≠ 1)
    (locus : Set X) [DecidablePred (· ∈ locus)] (c : X → I → P → k) (e : I → P → k)
    (T : (X → F) →ₗ[F] F) (hT : ∀ y, ‖T (columnMode ψ locus c y)‖ ≤ 1) :
    ‖T (columnDatum F locus c e)‖ ≤ ‖(Fintype.card k : F)‖⁻¹ ^ (Fintype.card P * Fintype.card I) := by
  rw [column_fourier ψ hψ, map_smul, map_sum, smul_eq_mul, norm_mul, norm_inv, norm_pow,
    ← inv_pow]
  refine mul_le_of_le_one_right (by positivity) ?_
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro y _
  rw [map_smul, smul_eq_mul, norm_mul, AddChar.norm_apply, one_mul]
  exact hT y

/-- The loss at the prime `N` is at most `f b` when the column has at most
`b` entries in a product of `f` copies of the residue field. -/
theorem column_lift_padic_le (N : ℕ) [Fact N.Prime] (hk : Fintype.card k = N)
    (ψ : AddChar (P → k) (PadicAlgCl N)) (hψ : ∀ p, ∃ t, ψ (Pi.single p t) ≠ 1)
    (locus : Set X) [DecidablePred (· ∈ locus)] (c : X → I → P → k) (e : I → P → k)
    (T : (X → PadicAlgCl N) →ₗ[PadicAlgCl N] PadicAlgCl N)
    (hT : ∀ y, ‖T (columnMode ψ locus c y)‖ ≤ 1)
    {b : ℕ} (hb : Fintype.card I ≤ b) :
    ‖T (columnDatum (PadicAlgCl N) locus c e)‖ ≤ (N : ℝ) ^ (Fintype.card P * b) := by
  apply (column_lift_norm_le ψ hψ locus c e T hT).trans
  have hn : ‖(N : PadicAlgCl N)‖⁻¹ = (N : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  rw [hk, hn]
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (Fact.out : N.Prime).one_lt.le
  exact pow_le_pow_right₀ hN (Nat.mul_le_mul_left _ hb)

omit [CharZero F] in
/-- The common gluing scalar and the direct class sums each cost at most
`m f b` in valuation. The number of terms is immaterial. -/
theorem glued_chain_norm_le [IsUltrametricDist F]
    {T : Type*} (s : Finset T) {m f b : ℕ} (a : T → F) (u : T → Fin m → F)
    (γ : F) {q : ℝ} (hq : 0 ≤ q) (ha : ∀ t ∈ s, ‖a t‖ ≤ 1)
    (hu : ∀ t ∈ s, ∀ i, ‖u t i‖ ≤ q ^ (f * b)) (hγ : ‖γ‖ ≤ q ^ (m * f * b)) :
    ‖γ * ∑ t ∈ s, a t * ∏ i, u t i‖ ≤ q ^ (2 * m * f * b) := by
  rw [norm_mul]
  apply (mul_le_mul hγ (ultra_chain_le s a u (pow_nonneg hq _) ha hu)
    (norm_nonneg _) (pow_nonneg hq _)).trans
  rw [← pow_mul, ← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => q ^ n) (by ring))

omit [CharZero F] in
/-- Each glued pair contributes its scalar and a natural-number
multiplicity. Moving the source operator across the preceding direct
lifts introduces only integral factors. -/
theorem glued_scalar_norm_le [IsUltrametricDist F] (t f b : ℕ)
    (a γ : ℕ → F) (count : ℕ → ℕ) {q : ℝ}
    (ha : ∀ j < t, ‖a j‖ ≤ q ^ (2 * f * b)) (hγ : ∀ i < 2 * t, ‖γ i‖ ≤ 1) :
    ‖∏ j ∈ Finset.range t, a j * (count j : F) * ∏ i ∈ Finset.range (2 * j + 2), γ i‖ ≤
      q ^ (2 * t * f * b) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _ ∈ Finset.range t, q ^ (2 * f * b) := by
      gcongr with j hj
      rw [norm_mul, norm_mul, norm_prod]
      have hj' := Finset.mem_range.mp hj
      have hprod : (∏ i ∈ Finset.range (2 * j + 2), ‖γ i‖) ≤ 1 := by
        apply le_trans (b := ∏ _ ∈ Finset.range (2 * j + 2), (1 : ℝ)) _ (by simp)
        gcongr with i hi
        have hi' := Finset.mem_range.mp hi
        exact hγ i (by omega)
      exact (mul_le_of_le_one_right (by positivity) hprod).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F _)).trans
          (ha j hj'))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      exact congrArg (fun n : ℕ => q ^ n) (by ring)

end Colmez
