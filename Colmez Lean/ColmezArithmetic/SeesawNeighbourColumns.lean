import ColmezArithmetic.SeesawPoleRows

/-!
# Columns of the marked unitary

The terminal part of a matrix determines both the residue classes of
its lattice and the integral preimages of their chosen representatives.
The matrix may have a further scaling away from the terminal places.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    {N : ℕ} {S : Finset (FinPlace E)} {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (a : I) (b : K)

local notation "η" => (normNegOne (E := E) : 𝔸f E)
local notation "p" => idem (S : Set (FinPlace E))
local notation "e" => terminalIdem S
local notation "A" => axisScale S π
local notation "W" => PairCells I J K
local notation "Y" => (1 : Matrix (I ⊕ K) (I ⊕ K) (𝔸f E))
local notation "Z" => (1 : Matrix J J (𝔸f E))
local notation "V" => markedAxis a b S

theorem neighbour_entry (r : I ⊕ K) (j : J) (w : W) :
    (markedNeighbour J hπ a b).val.val (r,j) w =
      Y r w.1 * Z j w.2 + A * (star (V w.1) * Z j w.2) * V r := by
  have hm : (markedNeighbour J hπ a b).val.val =
      (markedUnitary hπ a b).val.val ⊗ₖ Z := by simp [markedNeighbour]
  rw [hm]
  change (Y r w.1 + A * (V r * star (V w.1))) * Z j w.2 = _
  ring

omit [Fintype I] [Fintype J] [Fintype K] in
theorem axis_column (j : J) (w : W) :
    p * (star (V w.1) * Z j w.2) =
    p * (Y (.inl a) w.1 * Z j w.2 + η * (Y (.inr b) w.1 * Z j w.2)) := by
  obtain ⟨r|r,k⟩ := w
  · by_cases hr : r = a <;> simp [markedAxis,Matrix.one_apply,hr,Ne.symm]
  · by_cases hr : r = b
    · subst r
      simp only [markedAxis,Sum.elim_inr,ite_true,star_star,Matrix.one_apply,
        reduceCtorEq,ite_false,zero_mul,one_mul,zero_add]
      grind [idem_mul_self]
    · simp [markedAxis,Matrix.one_apply,hr,Ne.symm hr]

omit [WeilData E] in
private theorem entry_integral {B : Type} [DecidableEq B] (i j : B) :
    (1 : Matrix B B (𝔸f E)) i j ∈ Ô E := by
  rw [Matrix.one_apply]
  split <;> simp

omit [Fintype I] [Fintype K] in
private theorem axis_integral (r : I ⊕ K) : V r ∈ Ô E := by
  cases r with
  | inl i => simp only [markedAxis,Sum.elim_inl]; split <;> simp
  | inr k =>
    simp only [markedAxis,Sum.elim_inr]
    split
    · exact star_mem_Ô (mul_mem normNegOne.val.prop (idem_mem_Ô _))
    · exact zero_mem _

set_option maxHeartbeats 900000 in
theorem neighbour_poles {g : Gf E W}
    (hg : ∀ r w, e * g.val.val r w = e * (markedNeighbour J hπ a b).val.val r w) :
    PoleMatrix a b S N g := by
  have hm (j : J) (w : W) := neighbour_rows hπ
    (x := Y (.inl a) w.1 * Z j w.2) (y := Y (.inr b) w.1 * Z j w.2)
    (t := star (V w.1) * Z j w.2)
    (mul_mem (entry_integral (E := E) (.inl a) w.1) (entry_integral (E := E) j w.2))
    (mul_mem (entry_integral (E := E) (.inr b) w.1) (entry_integral (E := E) j w.2))
    (axis_column (S := S) a b j w)
    (mul_mem (star_mem_Ô (axis_integral (S := S) a b w.1)) (entry_integral (E := E) j w.2))
    (u := g.val.val (.inl a,j) w) (v := g.val.val (.inr b,j) w)
    (by rw [hg,neighbour_entry]; simp [markedAxis])
    (by rw [hg,neighbour_entry]; simp [markedAxis])
  refine ⟨fun w ↦ ⟨?_,?_,fun j ↦ (hm j w).1,fun j ↦ (hm j w).2.1,fun j ↦ (hm j w).2.2.1⟩,
    fun j w ↦ (hm j w).2.2.2⟩
  · intro i hi j
    rw [hg,neighbour_entry,show V (.inl i) = 0 by simp [markedAxis,hi],mul_zero,add_zero]
    exact mul_mem (idem_mem_Ô _) (mul_mem (entry_integral (E := E) _ _) (entry_integral (E := E) _ _))
  · intro k hk j
    rw [hg,neighbour_entry,show V (.inr k) = 0 by simp [markedAxis,hk],mul_zero,add_zero]
    exact mul_mem (idem_mem_Ô _) (mul_mem (entry_integral (E := E) _ _) (entry_integral (E := E) _ _))

end Colmez.Seesaw
