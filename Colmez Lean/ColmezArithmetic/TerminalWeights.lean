import ColmezArithmetic.StageDiagram
import Colmez.EvaluationTerminal

/-!
# Weights of the terminal source lattice

Compare the traces of the integral Schur matrices of AB and BA over ℤ[X].
Each coefficient counts a whole fiber of the degree function. This gives
a permutation of basis indices, even when some of the weights coincide.
The diagonal transposition uses the factorization from Axiom Math's
New.UpperBound.Divisibility.ColengthAtLevel, sumDegreeOf_eq.
-/
noncomputable section
open New Matrix Polynomial Finset Equiv
namespace Colmez.Arch

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {κ : ι → ℕ → ℕ}

def weight (i : WeylIndex n κ) (a : n) := ∑ τ, tableauWeight i τ a

theorem weight_polynomial (κ : ι → ℕ → ℕ) (a b : n) :
    (∑ i : WeylIndex n κ, (X : ℤ[X]) ^ weight i a) =
    ∑ i : WeylIndex n κ, (X : ℤ[X]) ^ weight i b := by
  let A : Matrix n n ℤ[X] :=
    (diagonal fun c : n => if c = a then (X : ℤ[X]) else 1).submatrix id (swap a b)
  let B : Matrix n n ℤ[X] := submatrix 1 (swap a b) id
  have hAB : A * B = diagonal fun c : n => if c = a then (X : ℤ[X]) else 1 := by simp [A, B]
  have hBA : B * A = diagonal fun c : n => if c = b then (X : ℤ[X]) else 1 := by
    simp [A, B, ← submatrix_mul, swap_apply_eq_iff]
  simpa [weight, hAB, hBA, schur_diagonal, prod_pow_eq_pow_sum]
    using trace_mul_comm (schur κ fun _ : ι => A) (schur κ fun _ : ι => B)

theorem weight_permutation (κ : ι → ℕ → ℕ) (a b : n) :
    ∃ e : Equiv.Perm (WeylIndex n κ), ∀ i, weight i a = weight (e i) b := by
  have h (k : ℕ) : Fintype.card {i : WeylIndex n κ // weight i a = k} =
      Fintype.card {i : WeylIndex n κ // weight i b = k} := by
    have ht := congrArg (fun p : ℤ[X] => p.coeff k) (weight_polynomial κ a b)
    simpa [finsetSum_coeff, coeff_X_pow, Fintype.card_subtype, eq_comm] using ht
  let e := fun k => Fintype.equivOfCardEq (h k)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

namespace Restriction
variable (d : Restriction ι) {C : Type}

theorem weight_sum (hn : Fintype.card n = d.k) (i : WeylIndex n d.input) :
    ∑ a, weight i a = d.marks.card * d.a := by
  simp only [weight]
  rw [sum_comm]
  have hs (τ : ι) : ∑ a, tableauWeight i τ a = d.singles τ := by
    refine (sum_tableauWeight i τ).trans ?_
    change ∑ h ∈ range (Fintype.card n), h * d.input τ h = _
    have hk : 2 ≤ d.k := Nat.mul_le_mul_left 2 d.hK
    rw [hn, sum_eq_single_of_mem 1 (mem_range.mpr hk)]
    · rw [d.source_row τ 1 hk, ite_eq_left (rfl : (1 : ℕ) = 1), one_mul]
    · intro h hh hne
      rw [d.source_row τ h (mem_range.mp hh), ite_eq_right hne, mul_zero]
  simp [hs, singles]

def classWeight (i : C × WeylIndex n d.input) := weight i.2

theorem class_permutation (a b : n) :
    ∃ e : Equiv.Perm (C × WeylIndex n d.input),
      ∀ i, d.classWeight i a = d.classWeight (e i) b := by
  obtain ⟨e, h⟩ := weight_permutation d.input a b
  exact ⟨Equiv.prodCongr (.refl C) e, fun i => h i.2⟩

theorem class_degree (C : Type) [Fintype C] (hn : Fintype.card n = d.k) (a : n) :
    d.k * (∑ i : C × WeylIndex n d.input, d.classWeight i a) =
      Fintype.card (C × WeylIndex n d.input) * (d.marks.card * d.a) := by
  rw [← hn]
  exact sum_weight_degrees d.classWeight a _ (fun i => d.weight_sum hn i.2)
    (fun b => d.class_permutation b a)

end Restriction
end Colmez.Arch
