import ColmezArithmetic.RankBranchTransport
import Lib.Weil.Unramified.HeckeGL
import Lib.GLn.SchurModule.SchurNorm

/-!
# Restricting algebraic forms through a transported branching matrix

The restriction proof adapts Axiom Math,
`New/UpperBound/Objects/Columns.lean`, lines 789–812 at revision
c578e9b1, under Apache 2.0. See `third_party/erh-totally-real`.
The block indexing, the small-space row bijection, and all weights
are arbitrary.
-/
noncomputable section
open New New.Space NumberField Fintype Matrix
namespace Colmez.RankChain

variable {Φ n n' X : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Fintype X] [DecidableEq X]
    {κ κ₀ : Φ → ℕ → ℕ} {e e₀ : Φ → ℤ} (p : n ≃ n') (ι : n' ⊕ Unit ≃ X)

def IntertwinesBlock (ι : n ⊕ Unit ≃ X) (e₀ e : Φ → ℤ)
    (B : Matrix (WeylIndex n κ₀) (WeylIndex X κ) ℂ) : Prop :=
  ∀ (g : Φ → GL n ℂ) (y : Φ → GL X ℂ),
    (∀ τ, (y τ).val = New.GL.blockScalar (fun _ : Φ ↦ ι) (fun τ ↦ (g τ).val) 1 τ) →
      B * weylRep κ e y = weylRep κ₀ e₀ g * B

theorem rename_intertwines {B : Matrix (WeylIndex n' κ₀) (WeylIndex X κ) ℂ}
    (hb : IntertwinesBlock ι e₀ e B) :
    IntertwinesBlock (renameBlock p ι) e₀ e (renameMatrix κ₀ p.symm * B) := by
  intro g y hy
  have he (τ : Φ) : (y τ).val =
      New.GL.blockScalar (fun _ : Φ ↦ ι) (fun w ↦ (reindexGL p (g w)).val) 1 τ := by
    rw [hy]
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨i,rfl⟩ := ι.surjective i
    obtain ⟨j,rfl⟩ := ι.surjective j
    cases i <;> cases j <;> simp [New.GL.blockScalar, renameBlock]
  rw [Matrix.mul_assoc, hb _ _ he, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * B) (renameMatrix_intertwines κ₀ e₀ p.symm g)

variable {E : Type} [Field E] [CMType E] {κ κ₀ : InfinitePlace E → ℕ → ℕ}
    {e e₀ : InfinitePlace E → ℤ} {ι : n ⊕ Unit ≃ X}
    {B : Matrix (WeylIndex n κ₀) (WeylIndex X κ) ℂ}

def border (ι : n ⊕ Unit ≃ X) : Gf E n →* Gf E X :=
  (U.block ι).comp (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f E))))

set_option maxHeartbeats 900000 in
def restrictBlock (hb : IntertwinesBlock ι e₀ e B) :
    AlgForm X κ e →ₗ[ℂ] AlgForm n κ₀ e₀ :=
  (B.mulVecLin.compLeft (U 1) ∘ₗ .funLeft ℂ (WeylIndex X κ → ℂ) (border ι)).restrict
    (p := AlgForm X κ e) (q := AlgForm n κ₀ e₀) (by
      rintro ψ ⟨smooth,equivariant⟩
      refine ⟨?_, fun γ g ↦ ?_⟩
      · have cont : Continuous (border (E := E) ι) := by
          refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)
          simp [U.sum, MonoidHom.inl]
          fun_prop
        exact ((rightStabilizer ψ).comap (border ι)).isOpen_mono (fun _ hk ↦ by simp [hk _])
          (smooth.preimage cont)
      simp [stdSpace_weightRep_apply, border]
      erw [block_embFin, equivariant, stdSpace_weightRep_apply]
      rw [mulVec_mulVec, hb _ _ _, ← mulVec_mulVec]
      simp [← ext_iff, New.GL.blockScalar]
      intro τ i j
      cases ι.symm i <;> cases ι.symm j <;> simp)

end Colmez.RankChain
