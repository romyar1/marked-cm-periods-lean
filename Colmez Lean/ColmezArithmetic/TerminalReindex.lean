import ColmezArithmetic.TerminalCovariance

/-!
# Reindex the last-column datum at the two ends of a lift

The source and target label sets can be unrelated. Integral extension
by zero, the matrix action and both determinant factors commute with
the two bijections.
-/

noncomputable section
open New New.IsSplitLevel Matrix
open scoped Classical
namespace Colmez.Terminal
variable {n m R S A : Type} (i : n ≃ R) (k : m ≃ S)

def relabel : (Matrix m n A → ℂ) →ₗ[ℂ] (Matrix S R A → ℂ) where
  toFun F T := F (T.submatrix k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype n] [Fintype m] [Fintype R] [Fintype S]
    {E : Type} [Field E] [CMType E] {P : Finset (FinPlace E)}
    {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]

theorem relabel_integral (f : Matrix m n (P → ZMod N) → ℂ) :
    relabel i k (Λ.liftFn f) = Λ.liftFn (relabel i k f) := by
  funext T
  refine dite_congr ?_ (fun _ => ?_) (fun _ => rfl)
  · apply propext
    exact ⟨fun h a b => by simpa using h (k.symm a) (i.symm b),fun h a b => h (k a) (i b)⟩
  · rfl

variable [DecidableEq n] [DecidableEq m] [DecidableEq R] [DecidableEq S]

omit [Fact N.Prime] in
theorem relabel_action (F : Matrix m n (LocProd P) → ℂ)
    (u : GL n (LocProd P)) (v : GL m (LocProd P)) :
    relabel i k (fun T : Matrix m n (LocProd P) => F (v⁻¹.val * T * u.val)) =
      fun T : Matrix S R (LocProd P) => relabel i k F ((reindexGL k v)⁻¹.val * T * (reindexGL i u).val) := by
  funext T
  change F _ = F (((reindexGL k v)⁻¹.val * T * (reindexGL i u).val).submatrix k i)
  rw [← map_inv, ← submatrix_mul_equiv _ _ _ i _, ← submatrix_mul_equiv _ _ _ k _]
  simp [reindexGL,submatrix_submatrix]

omit [Fact N.Prime] in
theorem relabel_char (χ : HeckeChar E) (l : ℕ) (u : GL n (LocProd P)) :
    edgeChar χ l (reindexGL i u) = edgeChar χ l u := by
  apply congrArg (New.Exchange.localChar P χ (-l)).toUnitHom
  exact Units.ext (det_submatrix_equiv_self i.symm u.val)

end Colmez.Terminal
