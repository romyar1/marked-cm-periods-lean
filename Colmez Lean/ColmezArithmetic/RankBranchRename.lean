import ColmezArithmetic.RankRename
import Lib.GLn.Branching.IntegralMap

/-!
# Branching after a change of rows

Conjugating the small block along a row bijection preserves its
determinant. The Schur matrix of that bijection therefore intertwines
the twisted representations, including negative determinant weights.
The one-dimensional branching assertion transports to the original
indices of the compact terminal space.
-/
noncomputable section
open New New.Space NumberField Fintype Matrix

namespace Colmez.RankChain

variable {Φ n n' X : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Fintype X] [DecidableEq X]
    (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (p : n ≃ n')

def renameMatrix : Matrix (WeylIndex n' κ) (WeylIndex n κ) ℂ :=
  schur κ fun _ : Φ ↦ Matrix.of fun (b : n') (a : n) ↦
    if p.symm b = a then (1 : ℂ) else 0

theorem renameMatrix_inv : renameMatrix κ p.symm * renameMatrix κ p = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
  rw [← mulVec_mulVec, one_mulVec]
  exact rename_leftInverse κ p v

private theorem permutation_matrix (g : GL n' ℂ) :
    let A := Matrix.of fun (b : n') (a : n) ↦ if p.symm b = a then (1 : ℂ) else 0
    A * (reindexGL p.symm g).val = g.val * A := by
  intro A
  refine Matrix.ext fun i j ↦ ?_
  have h : (A * (reindexGL p.symm g).val) i j = (reindexGL p.symm g).val (p.symm i) j := by
    simp [Matrix.mul_apply, A]
  rw [h]
  simp [Matrix.mul_apply, A, Equiv.symm_apply_eq]

set_option maxHeartbeats 800000 in
theorem renameMatrix_intertwines (g : Φ → GL n' ℂ) :
    renameMatrix κ p * weylRep κ e (fun τ ↦ reindexGL p.symm (g τ)) =
      weylRep κ e g * renameMatrix κ p := by
  have hf : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ := by
    simp [FitsRanks, rankAt, card_congr p]
  have hd : schurDetExp (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ = 0 := by
    ext
    simp [schurDetExp, rankAt, card_congr p]
  have he (τ : Φ) : (reindexGL p.symm (g τ)).det = (g τ).det :=
    Units.ext (det_submatrix_equiv_self p (g τ).val)
  let A := fun _ : Φ ↦ Matrix.of fun (b : n') (a : n) ↦ if p.symm b = a then (1 : ℂ) else 0
  have h := schur_mul_right hf A (fun τ ↦ (reindexGL p.symm (g τ)).val)
  rw [show (fun τ ↦ A τ * (reindexGL p.symm (g τ)).val) =
      (fun τ ↦ (g τ).val * A τ) from funext fun τ ↦ permutation_matrix p (g τ),
    schur_mul_left hf, hd] at h
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul] at h
  simp only [weylRep, MonoidHom.coe_mk, OneHom.coe_mk, he, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (_ • ·) h.symm

end Colmez.RankChain
