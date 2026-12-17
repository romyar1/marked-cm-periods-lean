import ColmezArithmetic.TerminalFrequency
import Lib.General.LinearAlgebra.TensorChains

/-!
# Simultaneous last-column modes on a chain

The only sums here are finite. The tensor identity comes before any
evaluation or valuation estimate.
-/
noncomputable section
open New Finset
open scoped Classical
namespace Colmez.Terminal

variable {S : ℕ → Type} [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {N f n : ℕ} [Fact N.Prime] (r : ℕ → ℕ) (χ : AddChar (Fin f → ZMod N) ℂ)

abbrev Frequencies (N f n : ℕ) (r : ℕ → ℕ) := ∀ j : Fin n, Column N f (r j)

variable (e : ∀ j, Column N f (r j)) (v : ∀ j, S j) (u : ∀ j, Column N f (r j) → S j)

def modeFactors (y : Frequencies N f n r) (j : ℕ) : S j :=
  if hj : j < n then u j (y ⟨j,hj⟩) else 0

theorem fourier_tensor (h : ∀ j < n, v j = ∑ y, frequency χ y (e j) • u j y) :
    TensorChain.pure v n =
      ∑ y : Frequencies N f n r, (∏ j, frequency χ (y j) (e j)) •
        TensorChain.pure (modeFactors r u y) n := by
  let w (j : ℕ) (z : Column N f (r j)) := frequency χ z (e j) • u j z
  let c (y : Frequencies N f n r) (j : ℕ) : ℂ :=
    if hj : j < n then frequency χ (y ⟨j,hj⟩) (e j) else 0
  let W (y : Frequencies N f n r) (j : ℕ) := c y j • modeFactors r u y j
  have hW (y : Frequencies N f n r) (i : Fin n) : W y i = w i (y i) := by
    simp [W,c,modeFactors,w]
  rw [TensorChain.pure_congr (g := v) (h := fun j => ∑ z, w j z) h,
    TensorChain.pure_sum w W hW]
  refine sum_congr rfl fun y _ => ?_
  rw [TensorChain.pure_smul (modeFactors r u y) (c y) n (g := W y) (fun _ _ => rfl),
    ← Fin.prod_univ_eq_prod_range]
  simp [c]

end Colmez.Terminal
