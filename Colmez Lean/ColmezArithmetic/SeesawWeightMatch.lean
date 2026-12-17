import ColmezArithmetic.SeesawRowScaling

/-!
# Divisibility from the support of an integral frame

An integral entry can connect rows of unequal valuation only where
it vanishes. This gives the required quotient in the integral finite
adeles and removes any choice of a local unit.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix Valued
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K I' J' K' : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (R : Set K)

theorem matched_factor {u d : 𝔸f E} (b : (𝔸f E)ˣ) (hu : u ∈ Ô E)
    (hm : ∀ w, v (d w) ≠ v (b.val w) → v (u w) = 0) :
    ∃ c ∈ Ô E, d * u = c * b.val := by
  refine ⟨d * u * b⁻¹.val,mem_Ô.mpr (fun w ↦ ?_),?_⟩
  · rw [finAdele_mul_apply,finAdele_mul_apply,map_mul,map_mul,mul_right_comm]
    by_cases he : v (d w) = v (b.val w)
    · rw [he,← map_mul,← finAdele_mul_apply,Units.mul_inv]
      simpa using mem_Ô.mp hu w
    · simp [hm w he]
  · rw [mul_assoc (d*u),Units.inv_mul,mul_one]

def sideUnit (j : PairCells I' J' K') : (𝔸f E)ˣ :=
  Sum.elim (fun _ ↦ 𝔪.generator) (fun _ ↦ star 𝔪.generator) j.1

theorem sideUnit_val (j : PairCells I' J' K') : (sideUnit 𝔪 j).val = sideWeight 𝔪 j := by
  obtain ⟨j|j,i⟩ := j <;> rfl

local notation "Y" => PairCells I' J' K'
local notation "X" => PairCells I J K

def WeightMatch (B : Matrix Y X (𝔸f E)) : Prop :=
  ∀ i j (w : FinPlace E), v (awayWeight 𝔪 R i w) ≠ v (sideWeight 𝔪 j w) →
    B j i (star w) = 0

theorem WeightMatch.divisible (B : Matrix Y X (𝔸f E)) (hB : IsIntMatrix (Ô E) B)
    (hm : WeightMatch 𝔪 R B) (e : 𝔸f E) (he : e ∈ Ô E) (i : X) (j : Y) :
    ∃ c ∈ Ô E, awayWeight 𝔪 R i * (1-e) * star (B j i) = c * sideWeight 𝔪 j := by
  rw [mul_assoc,← sideUnit_val]
  apply matched_factor _ (mul_mem (sub_mem (one_mem _) he) (star_mem_Ô (hB j i)))
  intro w hw
  rw [sideUnit_val] at hw
  rw [finAdele_mul_apply,map_mul,v_star_apply,hm i j w hw,map_zero,mul_zero]

end Colmez.Seesaw
