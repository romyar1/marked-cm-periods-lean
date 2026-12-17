import ColmezArithmetic.StageGram
import Colmez.EvaluationArch

/-!
# Tensor coordinates for evaluation at several points

Use the same integral Weyl embedding at every evaluation point.
Its block matrix is injective and its Hilbert column norm is
the sum of the squared Weyl norms at the chosen points.
-/
noncomputable section
open New Matrix Finset
open scoped Classical Matrix
namespace Colmez.Arch
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {κ : ι → ℕ → ℕ} {P : Type} [Fintype P]

abbrev Fill (n : Type) [Fintype n] (κ : ι → ℕ → ℕ) :=
  ColumnFilling (fun _ : ι => n) κ

def stack (P n : Type) [Fintype n] [DecidableEq n] (κ : ι → ℕ → ℕ) :
    Matrix (P × Fill n κ) (P × WeylIndex n κ) ℤ :=
  Matrix.of fun p q => if p.1 = q.1 then fillingMatrix (fun _ : ι => n) κ p.2 q.2 else 0

theorem stack_apply (v : P × WeylIndex n κ → ℂ) (p : P) (i : Fill n κ) :
    ((stack P n κ).map (Int.cast : ℤ → ℂ) *ᵥ v) (p, i) =
      (fillingMatrixOver ℂ (fun _ : ι => n) κ *ᵥ fun j => v (p, j)) i := by
  simp [stack, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    fillingMatrixOver]

theorem stack_injective (P n : Type) [Fintype P] [Fintype n] [DecidableEq n] (κ : ι → ℕ → ℕ) :
    Function.Injective ((stack P n κ).map (Int.cast : ℤ → ℂ)).mulVec := by
  obtain ⟨Q, hQ⟩ := exists_fillingMatrix_leftInverse (n := fun _ : ι => n) (κ := κ)
  have h : Q.map (Int.cast : ℤ → ℂ) * fillingMatrixOver ℂ (fun _ : ι => n) κ = 1 := by
    change Q.map ⇑(Int.castRingHom ℂ) * (fillingMatrix _ κ).map ⇑(Int.castRingHom ℂ) = _
    rw [← Matrix.map_mul, hQ, Matrix.map_one] <;> simp
  intro v w he
  funext ⟨p, j⟩
  have hp : fillingMatrixOver ℂ (fun _ : ι => n) κ *ᵥ (fun i => v (p, i)) =
      fillingMatrixOver ℂ (fun _ : ι => n) κ *ᵥ (fun i => w (p, i)) := by
    funext i
    rw [← stack_apply, ← stack_apply, he]
  have hj := congrArg (fun y => (Q.map (Int.cast : ℤ → ℂ) *ᵥ y) j) hp
  simpa only [mulVec_mulVec, h, one_mulVec] using hj

theorem stack_sq {r : ℕ} (V : Matrix (P × WeylIndex n κ) (Fin r) ℂ) (i : Fin r) :
    ‖hilbertColumns ((stack P n κ).map (Int.cast : ℤ → ℂ) * V) i‖ ^ 2 =
      ∑ p, weylNormSq (fun j => V (p, j) i) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [← tensor_norm_sq, EuclideanSpace.norm_sq_eq]
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (stack_apply (V.col i) p j)

end Colmez.Arch
