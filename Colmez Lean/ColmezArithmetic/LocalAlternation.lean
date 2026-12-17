import ColmezArithmetic.LocalSchur

/-!
# Alternation and the exact chain rule for all columns

The matrix of the substitution has one block of variables for each
place, output row, height and position within that height. After the
chain rule, every minor is right-multiplied by the basis change of its
list. Taking its determinant pays for the change exactly once, even
when many boxes belong to the column.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype MvPolynomial Matrix

variable {I n m R : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing R] {κ : I → ℕ → ℕ}

abbrev Position (m : Type) [Fintype m] := Σ h : Fin (card m), Fin h
abbrev Variables (I m : Type) [Fintype m] := I × m × Position m

abbrev Changes (I m R : Type) [Fintype m] :=
  I → (h : Fin (card m)) → Matrix (Fin h) (Fin h) R

/-- The product of the determinants, with the column multiplicities. -/
def multiplier (κ : I → ℕ → ℕ) (A : Changes I m R) : R :=
  ∏ i : I, ∏ h : Fin (card m), (A i h).det ^ κ i h

def act (u : Lists I n m R) (A : Changes I m R) : Lists I n m R :=
  fun i h => u i h * A i h

omit [DecidableEq I] [DecidableEq n] in
/-- Changes of directions are allowed to be singular. -/
theorem test_act (t : WeylIndex m κ) (u : Lists I n m R) (A : Changes I m R) :
    test t (act u A) = multiplier κ A • test t u := by
  have hc {h : ℕ} (i : I) (r : Fin h → m) (U : Matrix n (Fin h) R)
      (B : Matrix (Fin h) (Fin h) R) :
      (minorMatrix i r (U * B)).det = C B.det * (minorMatrix i r U).det := by
    have he : minorMatrix i r (U * B) = minorMatrix i r U * B.map C := by
      unfold minorMatrix
      rw [Matrix.map_mul (f := C)]
      exact (Matrix.mul_assoc _ _ _).symm
    rw [he, det_mul, mul_comm]
    exact congrArg (fun x => x * _) (RingHom.map_det C B).symm
  simp only [test, act, hc, Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    smul_eq_C_mul, multiplier, map_prod, map_pow]

/-- The block matrix of the substitution. -/
def substitution (u : Lists I n m R) : Matrix (I × m × n) (Variables I m) R :=
  Matrix.of fun x v => if x.1 = v.1 then
    if x.2.1 = v.2.1 then u v.1 v.2.2.1 x.2.2 v.2.2.2 else 0 else 0

/-- Product of alternating partial derivatives in the new variables. -/
def operators (R : Type) [CommRing R] (t : WeylIndex m κ) : MvPolynomial (Variables I m) R :=
  ∏ i : I, ∏ h : Fin (card m), ∏ j : Fin (κ i h),
    (Matrix.of fun a b : Fin h => X (i, (t i).1 h j a, (⟨h, b⟩ : Position m))).det

omit [DecidableEq n] in
theorem image_X (u : Lists I n m R) (i : I) (d : m) (h : Fin (card m)) (b : Fin h) :
    linSubst (substitution u) (X (i, d, (⟨h, b⟩ : Position m))) =
      ∑ a : n, X (i, d, a) * C (u i h a b) := by
  simp [linSubst, substitution, Fintype.sum_prod_type, ite_smul, smul_eq_C_mul, mul_comm]

omit [DecidableEq n] in
theorem linSubst_operators (t : WeylIndex m κ) (u : Lists I n m R) :
    linSubst (substitution u) (operators R t) = test t u := by
  simp only [operators, test, map_prod, AlgHom.map_det]
  refine prod_congr rfl fun i _ => prod_congr rfl fun h _ => prod_congr rfl fun j _ => ?_
  apply congrArg Matrix.det
  ext a b : 1
  exact image_X u i ((t i).1 h j a) h b

omit [DecidableEq n] in
/-- The jet of the original test times one determinant for each column
is the jet of a fixed polynomial in the direction variables. -/
theorem jet_alternation (t : WeylIndex m κ) (F : MvPowerSeries (I × m × n) R)
    (u : Lists I n m R) (A : Changes I m R) :
    multiplier κ A * jet R (test t u) F =
      jet R (operators R t) (MvPowerSeries.subst
        (fun x => linearSeries (substitution (act u A) x)) F) := by
  rw [jet_subst_linearSeries, linSubst_operators, test_act, LinearMap.map_smul₂, smul_eq_mul]

omit [DecidableEq I] [DecidableEq m] in
theorem multiplier_scaled (κ : I → ℕ → ℕ) (u : I → R) (A : Changes I m R) :
    multiplier κ (m := m) (fun i h => u i • A i h) =
      ∏ i : I, ∏ h : Fin (card m), (u i ^ (h : ℕ) * (A i h).det) ^ κ i h := by
  simp [multiplier]

omit [DecidableEq I] [DecidableEq m] in
theorem variable_count (I m : Type) [Fintype I] [Fintype m] :
    Fintype.card (Variables I m) ≤ Fintype.card I * Fintype.card m ^ 3 := by
  have hh : Fintype.card (Position m) ≤ Fintype.card m * Fintype.card m := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_le_sum (s := univ) (fun h _ => (h : Fin (Fintype.card m)).isLt.le)
  rw [Fintype.card_prod, Fintype.card_prod]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)).trans_eq
  ring

end Colmez.Local
