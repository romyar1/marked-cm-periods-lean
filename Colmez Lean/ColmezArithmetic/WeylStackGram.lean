import ColmezArithmetic.WeylStack
import Lib.GLn.SchurModule.SchurNorm

/-!
# Stacked Gram forms under independent row actions

Rational left translation can be chosen independently at each
evaluation point. We first separate the blocks, over the coefficient
field itself, before using complex unitarity on each one.
-/
noncomputable section
open New Matrix Finset
open scoped Classical Matrix
namespace Colmez.Arch
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {κ : ι → ℕ → ℕ} {P J R : Type} [Fintype P] [Fintype J] [CommRing R]

def blocks (f : P → Matrix J J R) : Matrix (P × J) (P × J) R :=
  Matrix.of fun i j => if i.1 = j.1 then f i.1 i.2 j.2 else 0

theorem blocks_product (f g : P → Matrix J J R) :
    blocks f * blocks g = blocks fun i => f i * g i := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp [blocks,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  by_cases h : p = q <;> simp [h]

omit [Fintype P] [Fintype J] in
theorem blocks_transpose (f : P → Matrix J J R) :
    (blocks f)ᵀ = blocks fun i => (f i)ᵀ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : p = q <;> simp [blocks,h,Ne.symm]

omit [Fintype P] [Fintype J] in
theorem blocks_map {R' : Type} [CommRing R'] (σ : R →+* R') (f : P → Matrix J J R) :
    (blocks f).map σ = blocks fun i => (f i).map σ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : p = q <;> simp [blocks,h]

theorem blocks_mul (f : P → Matrix J J R) {I : Type} (V : Matrix (P × J) I R)
    (p : P) (a : J) (j : I) :
    (blocks f * V) (p,a) j = (f p *ᵥ fun b => V (p,b) j) a := by
  simp [blocks,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mulVec,dotProduct]

theorem stack_gram (P n : Type) [Fintype P] [Fintype n] [DecidableEq n] (κ : ι → ℕ → ℕ) :
    (stack P n κ)ᵀ * stack P n κ = blocks fun _ : P => weylGram (fun _ : ι => n) κ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [← fillingMatrix_transpose_mul_self]
  simp [blocks,stack,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  rw [eq_comm (a := q) (b := p)]

variable {L : Type} [Field L]

theorem blocks_preserve (c : L →+* L) (f : P → Matrix (WeylIndex n κ) (WeylIndex n κ) L)
    (h : ∀ p, ((f p).map c)ᵀ * weylGramOver * f p = weylGramOver) :
    ((blocks f).map c)ᵀ * tensorGram L (stack P n κ) * blocks f =
      tensorGram L (stack P n κ) := by
  change ((blocks f).map c)ᵀ * (((stack P n κ)ᵀ * stack P n κ).map (Int.castRingHom L)) *
    blocks f = ((stack P n κ)ᵀ * stack P n κ).map (Int.castRingHom L)
  rw [stack_gram,blocks_map,blocks_transpose,blocks_map,blocks_product,blocks_product]
  exact congrArg blocks (funext h)

end Colmez.Arch
