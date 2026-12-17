import ColmezArithmetic.SeesawScaledNeighbour
import ColmezArithmetic.SeesawPlaneCoefficient

/-!
# Separating off the free middle coordinate

The auxiliary scaling may be placed on either side of the rank-one
unitary. This is because it acts trivially on the support of the
perturbation. The inverse scaling on the embedded columns therefore
cancels before the plane coefficient is added.
-/
noncomputable section
open New New.Space New.Seesaw New.Weil NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    {N : ℕ} {S : Finset (FinPlace E)} {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (a : I) (b : K) (𝔪 : Modulus E) (R : Set K)

local notation "e" => terminalIdem S
local notation "H" => markedUnitary hπ a b
local notation "T" => I ⊕ K
local notation "Z" => (1 : Matrix J J (𝔸f E))

def outerScale (S : Finset (FinPlace E)) (𝔪 : Modulus E) (R : Set K) (i : T) :=
  rowMultiplier 𝔪 S R (i,())

local notation "κ" => (outerScale S 𝔪 R : T → 𝔸f E)

theorem scale_commutes : (H).val.val * diagonal κ = diagonal κ * (H).val.val := by
  obtain ⟨hp,hq,hpq,he⟩ := scale_parts hπ
  have h : e * axisScale S π = axisScale S π := by unfold axisScale; grind
  have hmul (i : T) : κ i * axisScale S π = axisScale S π := by
    have hi : e * κ i = e := rowMultiplier_terminal 𝔪 S R (i,())
    rw [← h,← mul_assoc,mul_comm (κ i),hi]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,marked_entry,Matrix.one_apply]
  split
  · subst j; ring
  · rw [zero_add,mul_comm _ (κ j),← mul_assoc (κ j),hmul,← mul_assoc (κ i),hmul]

theorem scaled_kronecker :
    (scaledNeighbour J hπ a b 𝔪 R).val.val = (diagonal κ * (H).val.val) ⊗ₖ Z := by
  rw [← scale_commutes]
  have hk : (markedNeighbour J hπ a b).val.val = (H).val.val ⊗ₖ Z := by simp [markedNeighbour]
  refine Matrix.ext fun i j ↦ ?_
  rw [scaled_entry,hk]
  change ((H).val.val i.1 j.1 * Z i.2 j.2) * κ j.1 =
    ((H).val.val * diagonal κ) i.1 j.1 * Z i.2 j.2
  rw [Matrix.mul_diagonal,mul_right_comm]

omit [WeilData E] in
theorem outerScale_cancel (S : Finset (FinPlace E)) :
    diagonal (star (outerScale S 𝔪 R : T → 𝔸f E)) * diagonal (outerScale S 𝔪 R) = 1 := by
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (show (fun i : T ↦ star (outerScale S 𝔪 R i) * outerScale S 𝔪 R i) =
    fun _ ↦ (1 : 𝔸f E) from funext fun i ↦ rowMultiplier_norm 𝔪 S R (i,()))

end Colmez.Seesaw
