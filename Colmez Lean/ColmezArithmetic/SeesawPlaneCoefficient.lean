import ColmezArithmetic.SeesawNeighbourColumns

/-!
# Integral correction at the two middle string vectors

For each column of the rank-one matrix, take its source coordinate
divided by the terminal idele, restricted to the terminal places.
This choice simultaneously realizes the two congruences because
the marked linear combination is divisible by the idele.
-/
noncomputable section
open New New.Space New.Seesaw New.Weil NumberField Matrix Valued
open scoped Classical
namespace Colmez.Seesaw

variable {E I K : Type} [Field E] [CMType E] {N : ℕ} {S : Finset (FinPlace E)}
    {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)

local notation "p" => idem (S : Set (FinPlace E))
local notation "q" => star (idem (S : Set (FinPlace E)))
local notation "e" => terminalIdem S
local notation "A" => axisScale S π

include hπ in
theorem inverse_integral_off : (1-p) * π⁻¹.val ∈ Ô E := by
  apply mem_Ô.mpr
  intro w
  by_cases hw : w ∈ S <;> simp [hw,idele_inv_apply_and_ne_zero,hπ.v_apply]

include hπ in
theorem scale_clear : star π.val * A ∈ Ô E := by
  have hq : q ∈ Ô E := star_mem_Ô (idem_mem_Ô _)
  have hπi := (scale_integral hπ).1
  have he : star π.val * A = star π.val * (p * (π.val - 1)) + q * (1 - star π.val) := by
    rw [axisScale,mul_add,mul_left_comm (star π.val) q,mul_sub (star π.val),← star_mul',Units.mul_inv,
      star_one,mul_one]
  rw [he]
  exact add_mem (mul_mem (star_mem_Ô hπi) (mul_mem (idem_mem_Ô _) (sub_mem hπi (one_mem _))))
    (mul_mem hq (sub_mem (one_mem _) (star_mem_Ô hπi)))

variable [WeilData E] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (a : I) (b : K)

local notation "η" => (normNegOne (E := E) : 𝔸f E)
local notation "H" => markedUnitary hπ a b
local notation "V" => markedAxis a b S
local notation "L" => (1 : Matrix (I ⊕ K) (I ⊕ K) (𝔸f E))

def planeValue (j : I ⊕ K) : 𝔸f E := e * (π⁻¹.val * (H).val.val (.inl a) j)

theorem plane_supported (j : I ⊕ K) : e * planeValue hπ a b j = planeValue hπ a b j := by
  rw [planeValue,← mul_assoc,show e * e = e from idem_mul_self _]

theorem marked_entry (i j : I ⊕ K) :
    (H).val.val i j = L i j + A * (V i * star (V j)) := rfl

omit [Fintype I] [Fintype K] in
theorem markedAxis_mem (j : I ⊕ K) : V j ∈ Ô E := by
  cases j with
  | inl i => simp only [markedAxis,Sum.elim_inl]; split <;> simp
  | inr k =>
    simp only [markedAxis,Sum.elim_inr]
    split
    · exact star_mem_Ô (mul_mem normNegOne.val.prop (idem_mem_Ô _))
    · exact zero_mem _

theorem marked_entry_clear (i j : I ⊕ K) :
    star π.val * (H).val.val i j ∈ Ô E := by
  have hi : L i j ∈ Ô E := by rw [Matrix.one_apply]; split <;> simp
  rw [marked_entry,mul_add,← mul_assoc (star π.val) A]
  exact add_mem (mul_mem (star_mem_Ô (scale_integral hπ).1) hi)
    (mul_mem (scale_clear hπ) (mul_mem (markedAxis_mem _ _ _) (star_mem_Ô (markedAxis_mem _ _ _))))

theorem marked_entry_other (i j : I ⊕ K) (ha : i ≠ .inl a) (hb : i ≠ .inr b) :
    (H).val.val i j ∈ Ô E := by
  have h : V i = 0 := by cases i <;> simp_all [markedAxis]
  rw [marked_entry,h,zero_mul,mul_zero,add_zero,Matrix.one_apply]
  split <;> simp

set_option maxHeartbeats 950000 in
theorem column_divided (j : I ⊕ K) :
    π⁻¹.val * ((H).val.val (.inl a) j + η * (H).val.val (.inr b) j) ∈ Ô E := by
  obtain ⟨hp,hq,hpq,_⟩ := scale_parts hπ
  have hη : η * star η = -1 := by rw [mul_comm,star_normNegOne_mul_self]
  have hx : L (.inl a) j ∈ Ô E := by rw [Matrix.one_apply]; split <;> simp
  have hy : L (.inr b) j ∈ Ô E := by rw [Matrix.one_apply]; split <;> simp
  have ht : p * star (V j) = p * (L (.inl a) j + η * L (.inr b) j) := by
    simpa using axis_column (S := S) a b () (j,())
  have he : (H).val.val (.inl a) j + η * (H).val.val (.inr b) j =
      ((1-p)+p*π.val) * (L (.inl a) j + η * L (.inr b) j) := by
    rw [marked_entry,marked_entry,show V (.inl a) = 1 by simp [markedAxis],
      show V (.inr b) = star (η*p) by simp [markedAxis],star_mul']
    unfold axisScale
    grind
  rw [he,← mul_assoc,mul_add π⁻¹.val,mul_comm π⁻¹.val (1-p),mul_left_comm π⁻¹.val p,Units.inv_mul,mul_one]
  exact mul_mem (add_mem (inverse_integral_off hπ) (idem_mem_Ô _))
    (add_mem hx (mul_mem normNegOne.val.prop hy))

theorem source_correction (j : I ⊕ K) :
    planeValue hπ a b j - π⁻¹.val * (H).val.val (.inl a) j ∈ Ô E := by
  obtain ⟨hp,hq,hpq,he⟩ := scale_parts hπ
  have hh : (1-e)*A = 0 := by unfold axisScale; grind
  have hx : L (.inl a) j ∈ Ô E := by rw [Matrix.one_apply]; split <;> simp
  have h : planeValue hπ a b j - π⁻¹.val * (H).val.val (.inl a) j =
      -((1-e) * ((1-p)*π⁻¹.val) * L (.inl a) j) := by
    rw [planeValue,marked_entry]
    grind
  rw [h]
  exact neg_mem (mul_mem (mul_mem (sub_mem (one_mem _) (idem_mem_Ô _))
    (inverse_integral_off hπ)) hx)

theorem target_correction (j : I ⊕ K) :
    star η * planeValue hπ a b j - π⁻¹.val * (H).val.val (.inr b) j ∈ Ô E := by
  have hi := add_mem (source_correction hπ a b j) (column_divided hπ a b j)
  have hm : star η ∈ Ô E := star_mem_Ô normNegOne.val.prop
  convert mul_mem hm hi using 1
  have he : star η * η = -1 := star_normNegOne_mul_self
  grind

theorem last_correction (j : I ⊕ K) :
    -η * (π⁻¹.val * (H).val.val (.inr b) j) - π⁻¹.val * (H).val.val (.inl a) j ∈ Ô E := by
  convert neg_mem (column_divided hπ a b j) using 1
  ring

end Colmez.Seesaw
