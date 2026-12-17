import ColmezArithmetic.TerminalOrderedVacua
import ColmezArithmetic.SeesawFourier

/-!
# Combining the terminal shifts and auxiliary frequencies

The auxiliary translates vanish at the terminal places and their
conjugates. They survive projection, and the cross term in the
Heisenberg multiplication law is zero.
-/
noncomputable section
open New New.Space New.Seesaw New.Exchange New.stdLattice New.WeilData NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I : Type} [Field E] [CMType E] {S : Finset (FinPlace E)} {N : ℕ}

abbrev terminalIdem (S : Finset (FinPlace E)) := idem (S : Set (FinPlace E)).conjClosure

theorem pole_supported (y : S → ZMod N) :
    terminalIdem S * residueOverN y = residueOverN y := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  by_cases hw : w ∈ S
  · have hc : w ∈ (S : Set (FinPlace E)).conjClosure := Or.inl hw
    simp [terminalIdem,hc]
  · simp [hw]

theorem star_pole_supported (y : S → ZMod N) :
    terminalIdem S * star (residueOverN y) = star (residueOverN y) := by
  simpa [terminalIdem,mul_comm] using congrArg star (pole_supported y)

theorem zero_auxiliary (𝔪 : Modulus E) (hoff : ∀ w ∈ S, w ∉ 𝔪.places ∧ star w ∉ 𝔪.places)
    (z : I → Ô E) (i : I) : terminalIdem S * residueDisplacement 𝔪 z i = 0 := by
  have he : terminalIdem S * idem 𝔪.places = 0 := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    by_cases hw : w ∈ 𝔪.places
    · have hc : w ∉ (S : Set (FinPlace E)).conjClosure := by
        rintro (h|h)
        · exact (hoff w h).1 hw
        · exact (hoff (star w) h).2 (by rwa [star_star])
      simp [terminalIdem,hc]
    · simp [hw]
  change terminalIdem S * star (idem 𝔪.places * _) = 0
  rw [star_mul,mul_left_comm]
  have he' : terminalIdem S * star (idem 𝔪.places) = 0 := by
    simpa [terminalIdem,mul_comm] using congrArg star he
  rw [he',mul_zero]

variable [WeilData E] [Fintype I] [DecidableEq I] {ε : I → ℤˣ} (V : Space E I ε)

theorem terminal_shift (u v : I → 𝔸f E)
    (hu : ∀ i, terminalIdem S * u i = u i) (hv : ∀ i, terminalIdem S * v i = 0) (c : ℂ) :
    V.finHeisenbergOp u (V.projOn S (V.finHeisenbergOp v (c • V.vacElem))) =
      V.finHeisenbergOp (u + v) (c • V.vacElem) := by
  have hbox : v ∈ integralBox I (S : Set (FinPlace E)).conjClosure := by
    exact mem_integralBox.mpr fun i ↦ (hv i).symm ▸ zero_mem _
  have hz : star v ⬝ᵥ u = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have he : star (v i) * terminalIdem S = 0 := by
      simpa [terminalIdem,mul_comm] using congrArg star (hv i)
    change star (v i) * u i = 0
    rw [← hu i, ← mul_assoc, he, zero_mul]
  rw [map_smul,map_smul,projOn_finHeisenbergOp_vacElem,ite_eq_left hbox,map_smul,
    finHeisenbergOp_finHeisenbergOp,hz]
  simp

end Colmez.Seesaw
