import ColmezArithmetic.SeesawNeighbourColumns
import ColmezArithmetic.SeesawRowScaling
import ColmezArithmetic.SeesawOrientedCost

/-!
# The two pieces of the scaled neighbor

On the terminal places the diagonal factor disappears. Away from
them the rank-one factor disappears, and the resulting diagonal
formula gives the weighted integral matrix needed for the finite sum.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    {N : ℕ} {S : Finset (FinPlace E)} {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (a : I) (b : K) (𝔪 : Modulus E) (R : Set K)

local notation "e" => terminalIdem S
local notation "W" => PairCells I J K
local notation "Y" => (1 : Matrix (I ⊕ K) (I ⊕ K) (𝔸f E))
local notation "Z" => (1 : Matrix J J (𝔸f E))
local notation "L" => (1 : Matrix W W (𝔸f E))
local notation "H" => markedNeighbour J hπ a b

theorem neighbour_off (i w : W) :
    (1-e) * (H).val.val i w = (1-e) * L i w := by
  obtain ⟨hp,hq,hpq,he⟩ := scale_parts hπ
  have h : (1-e)*axisScale S π = 0 := by unfold axisScale; grind
  have hk : Y ⊗ₖ Z = L := by simp
  obtain ⟨r,j⟩ := i
  rw [neighbour_entry,mul_add,← mul_assoc (1-e) (_ * _),← mul_assoc (1-e) (axisScale S π),
    h,zero_mul,zero_mul,add_zero,← hk]
  rfl

variable (J) in
def scaledNeighbour : Gf E W := H * diagonalScale 𝔪 S R

local notation "U₀" => scaledNeighbour J hπ a b 𝔪 R

theorem scaled_entry (i w : W) : (U₀).val.val i w = (H).val.val i w * rowMultiplier 𝔪 S R w := by
  change ((H).val.val * diagonal (rowMultiplier 𝔪 S R : W → 𝔸f E)) i w = _
  rw [Matrix.mul_diagonal]

theorem scaled_poles : PoleMatrix a b S N U₀ := by
  apply neighbour_poles hπ
  intro i w
  rw [scaled_entry,mul_left_comm,rowMultiplier_terminal,mul_comm]

theorem scaled_weight (i w : W) :
    sideWeight 𝔪 i * (1-e) * (U₀).val.val i w =
      if i = w then awayWeight 𝔪 R i * (1-e) else 0 := by
  rw [scaled_entry,← mul_assoc,mul_assoc _ (1-e),neighbour_off,Matrix.one_apply]
  split
  · subst w
    rw [mul_one,rowMultiplier_weight]
  · simp

theorem scaled_away : (pairOrientation 𝔪).IntegralAway U₀ e := by
  intro i w
  change sideWeight 𝔪 i * (1-e) * (U₀).val.val i w ∈ Ô E
  rw [scaled_weight]
  split
  · exact mul_mem (awayWeight_mem _ _ _) (sub_mem (one_mem _) (idem_mem_Ô _))
  · exact zero_mem _

theorem scaled_adjoint {A : Type} (B : Matrix A W (𝔸f E)) (i : W) (j : A) :
    sideWeight 𝔪 i * ((U₀).val.val * Bᴴ) i j * (1-e) =
      awayWeight 𝔪 R i * (1-e) * star (B j i) := by
  rw [mul_right_comm,Matrix.mul_apply,Finset.mul_sum]
  simp only [← mul_assoc (sideWeight 𝔪 i * (1-e)),scaled_weight,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,conjTranspose_apply]

end Colmez.Seesaw
