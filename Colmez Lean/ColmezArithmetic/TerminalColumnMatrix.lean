import ColmezArithmetic.TerminalFrequency

/-!
# Fourier expansion of the actual split matrix datum

Coordinates are numbered only for Fourier inversion. The local function
is still supported on integral matrices in the distinguished bases.
-/
noncomputable section
open New New.IsSplitLevel NumberField Matrix Finset
open scoped Classical
namespace Colmez.Terminal

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {P : Finset (FinPlace E)} {N f r : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    (p : ↥P ≃ Fin f) (i : m ⊕ Unit ≃ Fin r) (χ : AddChar (Fin f → ZMod N) ℂ)

def columnNumbering : ((m ⊕ Unit) → ↥P → ZMod N) ≃ Column N f r :=
  Equiv.arrowCongr i (Equiv.arrowCongr p (Equiv.refl _))

def endColumn : Column N f r := columnNumbering p i lastBasisVector

def matrixColumn (T : Matrix (m ⊕ Unit) (n ⊕ Unit) (↥P → ZMod N)) :=
  columnNumbering p i (Tᵀ (.inr ()))

def matrixMode (y : Column N f r) : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn (columnMode χ Set.univ (matrixColumn p i) y)

omit [WeilData E] [DecidableEq n] in
theorem direct_fourier (hχ : ∀ q, ∃ x, χ (Pi.single q x) ≠ 1) :
    (Λ.directDatum : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) =
      ∑ y, frequency χ y (endColumn p i) • matrixMode p i χ y := by
  have he : (Λ.directDatum : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) =
      Λ.liftFn (columnDatum ℂ Set.univ (matrixColumn p i) (endColumn p i)) := by
    unfold directDatum lastColDatum
    apply congrArg Λ.liftFn
    funext T
    simp [columnDatum, matrixColumn, endColumn]
  rw [he, column_fourier χ hχ]
  simp only [Fintype.card_fin, ZMod.card, map_smul, map_sum, Finset.smul_sum,
    smul_smul, frequency, matrixMode]

end Colmez.Terminal
