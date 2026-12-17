import ColmezArithmetic.RankBranchRename
import Lib.Weil.Construction.ProductsAndTransport

/-!
# The same branching matrix on the terminal space

A change of rows in the small block carries an arbitrary intertwiner
to an intertwiner in the indexing of the upper diagram. Multiplicity
one there gives the required scalar in the lower indexing.
-/
noncomputable section
open New New.Space NumberField Fintype Matrix
namespace Colmez.RankChain

variable {Φ n n' X : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Fintype X] [DecidableEq X]
    {κ κ₀ : Φ → ℕ → ℕ} {e e₀ : Φ → ℤ} (p : n ≃ n') (ι : n' ⊕ Unit ≃ X)

def renameBlock := (Equiv.sumCongr p (Equiv.refl Unit)).trans ι

omit [Fintype Φ] [DecidableEq Φ] [Fintype X] [DecidableEq X] in
private theorem block_matrix (g : Φ → GL n' ℂ) (τ : Φ) :
    New.GL.blockScalar (fun _ : Φ ↦ renameBlock p ι)
      (fun w ↦ (reindexGL p.symm (g w)).val) 1 τ =
    New.GL.blockScalar (fun _ : Φ ↦ ι) (fun w ↦ (g w).val) 1 τ := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := ι.surjective i
  obtain ⟨j,rfl⟩ := ι.surjective j
  cases i <;> cases j <;> simp [New.GL.blockScalar, renameBlock]

private theorem unitary_reindex (g : GL n' ℂ) (hg : g.valᴴ * g.val = 1) :
    (reindexGL p.symm g).valᴴ * (reindexGL p.symm g).val = 1 := by
  let u : U (1 : Matrix n' n' ℂ) := ⟨g,by simpa [mem_U] using hg⟩
  have h := (U.reindex p.symm (submatrix_one_equiv p) u).prop
  simpa only [mem_U, mul_one] using! h

set_option maxHeartbeats 1000000 in
theorem rename_branch {B : Matrix (WeylIndex n' κ₀) (WeylIndex X κ) ℂ}
    (hb : SpansBranchingMaps (fun _ : Φ ↦ ι) e₀ e B) :
    SpansBranchingMaps (fun _ : Φ ↦ renameBlock p ι) e₀ e (renameMatrix κ₀ p.symm * B) := by
  intro T hT
  have h : ∃ c : ℂ, renameMatrix κ₀ p * T = c • B := by
    apply hb
    intro g hg
    obtain ⟨y,hy,h⟩ := hT (fun w ↦ reindexGL p.symm (g w))
      (fun w ↦ unitary_reindex p (g w) (hg w))
    refine ⟨y,fun w ↦ (hy w).trans (block_matrix p ι g w),?_⟩
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, renameMatrix_intertwines, Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  rw [← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, renameMatrix_inv, Matrix.one_mul]

variable {E : Type} [Field E] [CMType E]

theorem block_point {ε : n → ℤˣ}
    (h : (1 : X → ℤˣ) ∘ renameBlock p ι = ε ⊕ᵥ 1) (g : Gf E n) :
    (G.blockEmb h ((1,g),1)).2 = U.block ι (renamePoint p g,1) := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  obtain ⟨i,rfl⟩ := ι.surjective i
  obtain ⟨j,rfl⟩ := ι.surjective j
  change (U.block (renameBlock p ι) (g,1)).val.val _ _ = _
  cases i <;> cases j <;> simp [renameBlock, renamePoint, U.reindex]
  rfl

end Colmez.RankChain
