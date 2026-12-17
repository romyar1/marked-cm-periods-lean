import ColmezArithmetic.TerminalVacuumCut

/-!
# The intrinsic additive character on the split residue product

The self-dual character on the finite adeles descends after division
by the split prime. In particular each component is nontrivial. The
proof uses the self-duality of the integral adeles and never chooses
a complex primitive root of unity.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.stdLattice New.Exchange NumberField
open Matrix Finset SemilocalField
open scoped Classical
namespace Colmez.Terminal

variable {E : Type} [Field E] [CMType E] {P : Finset (FinPlace E)} {N : ℕ}
    [Fact N.Prime] [Λ : IsSplitLevel P N]

theorem residue_digit (y : P → ZMod N) :
    ∃ x : O (F := LocProd P), x.val = evalPlaces P ((N : 𝔸f E) * residueOverN y) ∧
      Λ.reduction x = y := by
  obtain ⟨_,h⟩ := Λ.terminal_residue_exists (residueOverN y)
  have hi := ((h y).mp (by simp)).1
  let x : O (F := LocProd P) := ⟨evalPlaces P ((N : 𝔸f E) * residueOverN y), by
    simpa +contextual [mem_O_locProd, idem_mul_mem_Ô] using hi⟩
  exact ⟨x,rfl,(terminal_reduction_iff (x := x) (u := residueOverN y) rfl).mpr (by simp)⟩

variable [WeilData E]

theorem digit_phase (x : O (F := LocProd P)) (u : 𝔸f E)
    (hx : x.val = evalPlaces P ((N : 𝔸f E) * u)) (hu : idem P * u = u) :
    psiN (Λ.reduction x) = selfDualAddChar E (-u) := by
  have hi := (terminal_reduction_iff hx).mp rfl
  rw [mul_sub, hu, idem_mul_residueOverN] at hi
  exact selfDualAddChar_congr 0 hi (by simp [sub_eq_add_neg,← add_assoc])

theorem phase_add (x y : P → ZMod N) : psiN (x+y) = psiN x * psiN y := by
  obtain ⟨u,hu,hx⟩ := residue_digit x
  obtain ⟨v,hv,hy⟩ := residue_digit y
  have h := digit_phase (N := N) (u+v) (residueOverN x + residueOverN y)
    (by simp [hu,hv,mul_add]) (by rw [mul_add,idem_mul_residueOverN,idem_mul_residueOverN])
  rw [map_add,hx,hy,neg_add,AddChar.map_add_eq_mul] at h
  exact h

theorem phase_mul (y : P → ZMod N) {u : 𝔸f E} {x : O (F := LocProd P)}
    (hx : x.val = evalPlaces P u) :
    psiN (y * Λ.reduction x) = selfDualAddChar E (-(residueOverN y * u)) := by
  obtain ⟨v,hv,hy⟩ := residue_digit y
  have h := digit_phase (N := N) (v*x) (residueOverN y * u)
    (by simp only [Subring.coe_mul, hv,hx,← mul_assoc,map_mul])
    (by rw [← mul_assoc,idem_mul_residueOverN])
  rwa [map_mul,hy] at h

end Colmez.Terminal
