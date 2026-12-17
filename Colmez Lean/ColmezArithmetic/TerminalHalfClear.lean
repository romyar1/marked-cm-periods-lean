import ColmezArithmetic.TerminalLocalShift
import ColmezArithmetic.RankDisjointVacua

/-!
# Clearing the induced half of a split prime

The local multiplier is the rational prime on the conjugate of the
Schrödinger half and one everywhere else. At the places above this
prime, the auxiliary displacement vanishes.
-/
noncomputable section
open New New.Space New.stdLattice New.IsSplitLevel NumberField
open scoped Classical
namespace Colmez.Terminal
open Colmez.Seesaw
variable {E I : Type} [Field E] [CMType E] {P S : Finset (FinPlace E)} {N : ℕ}

def halfClear (P : Finset (FinPlace E)) (N : ℕ) : 𝔸f E :=
  let a := star (idem (P : Set (FinPlace E)))
  N * a + (1 - a)

theorem halfClear_mem (P : Finset (FinPlace E)) (N : ℕ) : halfClear P N ∈ Ô E := by
  have hi := star_mem_Ô (idem_mem_Ô (P : Set (FinPlace E)))
  exact add_mem (mul_mem (natCast_mem _ _) hi) (sub_mem (one_mem _) hi)

theorem clear_simple {u : I → 𝔸f E}
    (hu : ∀ i, (N : 𝔸f E) * u i ∈ Ô E ∧ star (idem (P : Set (FinPlace E))) * u i = u i) :
    u ∈ localPeriods I N (halfClear P N) := by
  intro i w _
  have he : halfClear P N * u i = N * u i := by
    simp only [halfClear,add_mul,sub_mul,mul_assoc,one_mul,(hu i).2,sub_self,add_zero]
  rw [he]
  exact mem_Ô.mp (hu i).1 w

theorem clear_disjoint (hS : IsSplitLevel S N) {v : I → 𝔸f E}
    (hv : ∀ i, terminalIdem S * v i = 0) (d : 𝔸f E) :
    v ∈ localPeriods I N d := by
  intro i w hw
  have hm := (hS.natCast_mem_iff w).mp hw
  have hi : (v i) w = 0 := by
    simpa [terminalIdem,hm] using congrArg (evalAt w) (hv i)
  simp [hi]

end Colmez.Terminal
