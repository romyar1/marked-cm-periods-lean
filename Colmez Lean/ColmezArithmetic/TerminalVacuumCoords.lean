import ColmezArithmetic.TerminalVacua
import ColmezArithmetic.TerminalReindex

/-!
# The split vacuum in arbitrarily ordered coordinates

The sum in the phase and all the integrality conditions use the
same bijection. This also works for a product of two different
coordinate sets.
-/
noncomputable section
open New New.IsSplitLevel New.Space New.Seesaw New.stdLattice Matrix Finset
open scoped Classical TensorProduct
namespace Colmez.Terminal
variable {E α β : Type} [Field E] [CMType E] [WeilData E]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P : Finset (FinPlace E))

omit [WeilData E] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem box_coords (x : β → 𝔸f E) :
    boxIndicator α P (x ∘ e) = boxIndicator β P x := by
  have h : (x ∘ e) ∈ integralBox α P ↔ x ∈ integralBox β P := by
    simp only [mem_integralBox,Function.comp_apply]
    constructor
    · intro h b
      simpa using h (e.symm b)
    · exact fun h a => h (e a)
  simp only [boxIndicator,h]

omit [DecidableEq α] [DecidableEq β] in
theorem act_coords (x : β → 𝔸f E) (y : α → 𝔸f E) :
    schrodingerAct P (y ∘ e.symm) (boxIndicator β P) x =
      schrodingerAct P y (boxIndicator α P) (x ∘ e) := by
  rw [schrodingerAct_apply,schrodingerAct_apply,← box_coords e P (x + _)]
  have he : (x + y ∘ e.symm) ∘ e = (x ∘ e) + y := by ext a; simp
  rw [he]
  have hd : star (y ∘ e.symm) ⬝ᵥ idem (P : Set (FinPlace E)) • (x + (x + y ∘ e.symm)) =
      star y ⬝ᵥ idem (P : Set (FinPlace E)) • ((x ∘ e) + (x ∘ e + y)) := by
    unfold dotProduct
    rw [← Equiv.sum_comp e]
    simp
  rw [hd]

end Colmez.Terminal
