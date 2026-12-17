import Lib.GLn.SchurModule.WeylKernel
import Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Lib.Adelic.Unitary.ComponentsAndBlockSums

/-!
# Transport of the compact endpoint along a bijection of the rows

The Schur matrix of the permutation carries every Weyl evaluation
vector to the evaluation vector of the relabelled array. Applying
the inverse row permutation recovers the initial vector. In
particular, no identification of arbitrarily chosen tableau bases
is required.
-/

noncomputable section

open New New.Space NumberField Fintype Matrix

namespace Colmez.RankChain

variable {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] (κ : Φ → ℕ → ℕ) (p : n ≃ n')

def renameRows : (WeylIndex n κ → ℂ) →ₗ[ℂ] (WeylIndex n' κ → ℂ) :=
  (schur κ fun _ : Φ ↦ Matrix.of fun (b : n') (a : n) ↦
    if p.symm b = a then (1 : ℂ) else 0).mulVecLin

theorem rename_eval (y : (Σ _ : Φ, n) × ℕ → ℂ) :
    renameRows κ p (weylEval (fun _ : Φ ↦ n) κ y) =
      weylEval (fun _ : Φ ↦ n') κ fun x ↦ y (⟨x.1.1, p.symm x.1.2⟩, x.2) := by
  have hf : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ := by
    simp [FitsRanks, rankAt, card_congr p]
  have hd : schurDetExp (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ = 0 := by
    ext
    simp [schurDetExp, rankAt, card_congr p]
  rw [renameRows, mulVecLin_apply, schur_mulVec_weylEval_of_schurDetExp_eq_zero hf hd]
  simp

theorem rename_leftInverse : Function.LeftInverse (renameRows κ p.symm) (renameRows κ p) := by
  have he : (renameRows κ p.symm).comp (renameRows κ p) = LinearMap.id := by
    refine New.GL.ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ
    rw [LinearMap.comp_apply, rename_eval, rename_eval, LinearMap.id_apply]
    simp
  exact fun v ↦ LinearMap.congr_fun he v

variable {E : Type} [Field E] [CMType E]

/-- The adelic argument is relabelled by the same bijection as the rows. -/
def renamePoint : Gf E n ≃* Gf E n' :=
  U.reindex p (submatrix_one_equiv p.symm)

variable {κ₀ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- Read off the coordinates of an algebraic form in the new row system. -/
def readForm : AlgForm n κ₀ e →ₗ[ℂ] (Gf E n' → WeylIndex n' κ₀ → ℂ) where
  toFun f x := renameRows κ₀ p (f.val ((renamePoint p).symm x))
  map_add' f g := by funext x; exact map_add (renameRows κ₀ p) _ _
  map_smul' c f := by funext x; exact map_smul (renameRows κ₀ p) _ _

theorem readForm_injective : Function.Injective (readForm (κ₀ := κ₀) (e := e) p) := by
  intro f g he
  apply Subtype.ext
  funext x
  apply (rename_leftInverse κ₀ p).injective
  simpa only [readForm, LinearMap.coe_mk, AddHom.coe_mk, MulEquiv.symm_apply_apply] using
    congrFun he (renamePoint p x)

end Colmez.RankChain
