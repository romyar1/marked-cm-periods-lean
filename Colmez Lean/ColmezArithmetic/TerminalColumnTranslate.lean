import ColmezArithmetic.TerminalPhaseColumn

/-!
# The column mode as a translated vacuum

The translating vector is the conjugate of the column with entries
minus y over N. Its support is opposite the Schrödinger half.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.stdLattice New.Exchange New.Seesaw NumberField
open Matrix Finset SemilocalField
open scoped Classical Matrix
namespace Colmez.Terminal

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
    {P : Finset (FinPlace E)} {N f r : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    [Fintype n] [Fintype m]

omit [WeilData E] [Fact N.Prime] Λ in
theorem column_dot (y : m → P → ZMod N) (u : m × (n ⊕ Unit) → 𝔸f E) :
    terminalColumn n y ⬝ᵥ (idem (P : Set (FinPlace E)) • u) =
      (fun j => -residueOverN (y j)) ⬝ᵥ (fun j => u (j,.inr ())) := by
  simp [dotProduct, Fintype.sum_prod_type, terminalColumn, ← mul_assoc,
    mul_comm (residueOverN _), idem_mul_residueOverN]

omit [Fact N.Prime] in
theorem column_action (y : m → P → ZMod N) (u : m × (n ⊕ Unit) → 𝔸f E) :
    schrodingerAct P (star (terminalColumn n y)) (boxIndicator _ P) u =
      selfDualAddChar E ((fun j => -residueOverN (y j)) ⬝ᵥ (fun j => u (j,.inr ()))) *
        boxIndicator _ P u := by
  have hs : star (idem (P : Set (FinPlace E))) • star (terminalColumn n y) =
      star (terminalColumn n y) := by
    rw [← star_smul]
    congr 1
    funext x
    obtain ⟨j,k⟩ := x
    cases k <;> simp [terminalColumn,idem_mul_residueOverN]
  nth_rw 1 [← hs]
  simp only [IsSchwartzBruhat.schrodingerAct_star_idem_smul Λ.terminalApart,star_star,column_dot]

variable (p : ↥P ≃ Fin f) (i : m ⊕ Unit ≃ Fin r)

set_option maxHeartbeats 850000 in
theorem column_translate (y : Column N f r) (u : (m ⊕ Unit) × (n ⊕ Unit) → 𝔸f E) :
    matrixMode p i (residueCharacter p) y ((vecToMatrix u).map (evalPlaces P)) =
      schrodingerAct P (star (terminalColumn n ((columnNumbering p i).symm y))) (boxIndicator _ P) u := by
  rw [column_action, matrixMode, liftFn_apply]
  have hi : (∀ a b, ((vecToMatrix u).map (evalPlaces P)) a b ∈ O) ↔
      u ∈ integralBox _ (P : Set (FinPlace E)) := by
    simp [mem_O_locProd,mem_integralBox,idem_mul_mem_Ô,vecToMatrix]
  by_cases hu : u ∈ integralBox _ (P : Set (FinPlace E))
  · rw [dite_eq_left (hi.mpr hu), boxIndicator, ite_eq_left hu, mul_one]
    simp only [columnMode,Set.mem_univ,↓reduceIte,matrixColumn,read_column]
    let v (a : m ⊕ Unit) : O (F := LocProd P) :=
      ⟨evalPlaces P (u (a,.inr ())),hi.mpr hu a (.inr ())⟩
    exact phase_dot ((columnNumbering p i).symm y) v (fun j => u (j,.inr ())) (fun _ => rfl)
  · rw [dite_eq_right (mt hi.mp hu), boxIndicator, ite_eq_right hu, mul_zero]

end Colmez.Terminal
