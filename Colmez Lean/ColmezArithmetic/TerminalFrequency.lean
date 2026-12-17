import ColmezArithmetic.TerminalClassSum

/-!
# Fourier coefficients in the last column

A frequency is selected by a linear functional on the finite set of
column values. Its value on a mode is exactly zero or one. Its value on
the last-column indicator retains the full Fourier normalization.
-/
noncomputable section
open New Matrix Finset
open scoped Classical
namespace Colmez.Terminal

variable {F : Type} [NormedField F] [CharZero F] {N f r : ℕ} [Fact N.Prime]
    (ψ : AddChar (Fin f → ZMod N) F)

abbrev Column (N f r : ℕ) := Fin r → Fin f → ZMod N

def frequency (y e : Column N f r) : F :=
  ((N : F) ^ (f * r))⁻¹ * ψ (-(y ⬝ᵥ e))

variable {X : Type} (insert : Column N f r → X) (get : X → Column N f r)

def selectMode (y : Column N f r) : (X → F) →ₗ[F] F :=
  ∑ e, frequency ψ y e • LinearMap.proj (insert e)

omit [CharZero F] in
theorem select_apply (y : Column N f r) (g : X → F) :
    selectMode ψ insert y g = ∑ e, frequency ψ y e * g (insert e) := by
  simp only [selectMode,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

variable (U : Set X) [DecidablePred (· ∈ U)] (hU : ∀ x, x ∈ U)

include hU in
omit [CharZero F] in
theorem select_indicator (h : Function.LeftInverse get insert) (y e : Column N f r) :
    selectMode ψ insert y (columnDatum F U get e) = frequency ψ y e := by
  simp [select_apply, columnDatum, h _, hU]

include hU in
theorem select_mode (h : Function.LeftInverse get insert)
    (hψ : ∀ p, ∃ x, ψ (Pi.single p x) ≠ 1) (y z : Column N f r) :
    selectMode ψ insert y (columnMode ψ U get z) = if z = y then 1 else 0 := by
  have he (e : Column N f r) :
      ψ (-(y ⬝ᵥ e)) * ψ (z ⬝ᵥ e) = ψ (e ⬝ᵥ (z - y)) := by
    rw [← ψ.map_add_eq_mul, dotProduct_comm e, sub_dotProduct, sub_eq_add_neg, add_comm]
  simp only [select_apply, columnMode, hU, ↓reduceIte, h _, frequency, mul_assoc, he,
    ← Finset.mul_sum]
  by_cases hy : z = y
  · have hn : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero
    simp [hy, pow_mul, hn, ZMod.card]
  · rw [column_character_sum_zero ψ hψ _ (sub_ne_zero.mpr hy)]
    simp [hy]

end Colmez.Terminal
