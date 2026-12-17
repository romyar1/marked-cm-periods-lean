import ColmezArithmetic.TerminalResidueOrthogonal
import ColmezArithmetic.TerminalColumnMatrix

/-!
# Reindexing the finite pairing and computing the adelic phase

The numbering of the split factors and target rows drops out of the
pairing. The exponent of the self-dual character is the dot product
with the column having entries minus y over N.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.stdLattice New.Exchange NumberField
open Matrix Finset SemilocalField
open scoped Classical Matrix
namespace Colmez.Terminal

variable {E m : Type} [Field E] [CMType E] [WeilData E]
    {P : Finset (FinPlace E)} {N f r : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    [Fintype m] [DecidableEq m]
    (p : ↥P ≃ Fin f) (i : m ⊕ Unit ≃ Fin r)

omit [DecidableEq m] in
theorem read_column (y : Column N f r) (c : m ⊕ Unit → P → ZMod N) :
    residueCharacter p (y ⬝ᵥ columnNumbering p i c) =
      psiN ((columnNumbering p i).symm y ⬝ᵥ c) := by
  apply congrArg (fun x : P → ZMod N => psiN x)
  funext w
  simp only [dotProduct,Function.comp_apply,Finset.sum_apply,Pi.mul_apply]
  rw [← i.sum_comp]
  simp [columnNumbering,Equiv.arrowCongr]

def localCharacter : AddChar (P → ZMod N) ℂ :=
  ⟨psiN,by simp [psiN,residue_zero],phase_add⟩

variable {T : Type} [Fintype T]

theorem phase_dot (y : T → P → ZMod N) (x : T → O (F := LocProd P)) (u : T → 𝔸f E)
    (hx : ∀ j, (x j).val = evalPlaces P (u j)) :
    psiN (y ⬝ᵥ (Λ.reduction ∘ x)) =
      selfDualAddChar E ((fun j => -residueOverN (y j)) ⬝ᵥ u) := by
  change (localCharacter (P := P) (N := N)) _ = _
  rw [dotProduct,dotProduct,AddChar.map_sum_eq_prod,AddChar.map_sum_eq_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [neg_mul]
  exact phase_mul (y j) (hx j)

end Colmez.Terminal
