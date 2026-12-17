import ColmezArithmetic.TerminalResiduePhase

/-!
# Nontriviality at every weight place

If one component were trivial, the supported vector with a simple
pole and numerator one would pair trivially with the integral adeles.
This contradicts self-duality.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.stdLattice New.Exchange NumberField
open Matrix Finset SemilocalField
open scoped Classical
namespace Colmez.Terminal

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {P : Finset (FinPlace E)} {N f : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]

set_option maxHeartbeats 600000 in
theorem phase_nontrivial (w : ↥P) : ∃ c : ZMod N, psiN (Pi.single w c) ≠ 1 := by
  by_contra! h
  let y : P → ZMod N := Pi.single w 1
  have hi : -residueOverN y ∈ Ô E := by
    apply (forall_selfDualAddChar_mul_eq_one_iff _).mp
    intro u hu
    let x : O (F := LocProd P) := ⟨evalPlaces P u,evalPlaces_mem_O u hu⟩
    rw [neg_mul, ← phase_mul (x := x) y (u := u) rfl]
    have he : y * Λ.reduction x = Pi.single w (Λ.reduction x w) := by
      ext v
      by_cases hv : v = w
      · subst v
        simp [y]
      · simp [y,Pi.single_eq_of_ne hv]
    rw [he,h]
  have hz : y = 0 := by
    apply integral_residue
    exact mul_mem (idem_mem_Ô _) hi
  have h1 := congrFun hz w
  simp [y] at h1

def residueCharacter (p : ↥P ≃ Fin f) : AddChar (Fin f → ZMod N) ℂ where
  toFun x := psiN (x ∘ p)
  map_zero_eq_one' := by
    change psiN (0 : P → ZMod N) = 1
    simp [psiN,residue_zero]
  map_add_eq_mul' x y := phase_add (x ∘ p) (y ∘ p)

theorem residue_nontrivial (p : ↥P ≃ Fin f) (i : Fin f) :
    ∃ c : ZMod N, residueCharacter p (Pi.single i c) ≠ 1 := by
  obtain ⟨c,h⟩ := phase_nontrivial (N := N) (p.symm i)
  refine ⟨c,?_⟩
  change psiN (Pi.single i c ∘ p) ≠ 1
  have he : Pi.single i c ∘ p = Pi.single (p.symm i) c := by
    ext x
    by_cases hx : x = p.symm i
    · subst x
      simp
    · simp [Pi.single_eq_of_ne hx,Pi.single_eq_of_ne (mt p.eq_symm_apply.mpr hx)]
  rwa [he]

end Colmez.Terminal
