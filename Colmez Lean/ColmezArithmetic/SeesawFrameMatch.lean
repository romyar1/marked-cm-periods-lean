import ColmezArithmetic.SeesawWeightMatch
import ColmezArithmetic.SeesawScaledNeighbour

/-!
# Passing the row support test from the embedding to an integral lift

At every place where the two weights differ the isotropic correction
vanishes. The other part of the lift is obtained by scaling the
columns of the embedding, hence has the same zero entries.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix Valued
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K I' J' K' : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (R : Set K) {S : Finset (FinPlace E)}

local notation "Y" => PairCells I' J' K'
local notation "X" => PairCells I J K
local notation "e" => terminalIdem S

theorem weight_mismatch_off (hoff : ∀ w ∈ S, w ∉ 𝔪.places ∧ star w ∉ 𝔪.places)
    (i : X) (j : Y) (w : FinPlace E)
    (h : v (awayWeight 𝔪 R i w) ≠ v (sideWeight 𝔪 j w)) :
    e (star w) = 0 := by
  rw [terminalIdem,idem_apply]
  apply ite_eq_right
  intro hw
  have hw' : w ∉ 𝔪.places ∧ star w ∉ 𝔪.places := by
    rcases hw with hw|hw
    · simpa [and_comm] using hoff (star w) hw
    · exact hoff w (by simpa using hw)
  have h1 := 𝔪.generator_apply_of_notMem hw'.1
  have h2 := 𝔪.generator_apply_of_notMem hw'.2
  apply h
  obtain ⟨i|k,a⟩ := i <;> obtain ⟨j|l,b⟩ := j <;>
    simp [awayWeight,sideWeight,h1,h2,apply_ite] <;> split <;> simp [h1,h2]

variable [WeilData E] {N : ℕ} {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (a : I) (b : K)

local notation "U₀" => scaledNeighbour J hπ a b 𝔪 R

theorem scaled_off (i w : X) :
    (1-e) * (U₀).val.val i w = if i = w then (1-e) * rowMultiplier 𝔪 S R w else 0 := by
  rw [scaled_entry,← mul_assoc,neighbour_off,Matrix.one_apply]
  split <;> simp

theorem lifted_off {A P : Type} [Fintype P] (M : Matrix A X (𝔸f E)) (T : Matrix A P (𝔸f E))
    (C : Matrix P X (𝔸f E)) (hC : e • C = C) (j : A) (i : X) :
    (1-e) * (M * (U₀).val.val + T * C) j i =
      M j i * ((1-e) * rowMultiplier 𝔪 S R i) := by
  have hz : (1-e) * (T*C) j i = 0 := by
    have hc : e • (T*C) = T*C := by rw [← Matrix.mul_smul,hC]
    rw [sub_mul,one_mul]
    exact sub_eq_zero.mpr (congrArg (fun B ↦ B j i) hc.symm)
  rw [Matrix.add_apply,mul_add,hz,add_zero,Matrix.mul_apply,Finset.mul_sum]
  simp only [mul_left_comm (1-e) (M j _),scaled_off,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem lifted_match {P : Type} [Fintype P] (M : Matrix Y X (𝔸f E)) (T : Matrix Y P (𝔸f E))
    (C : Matrix P X (𝔸f E)) (hC : e • C = C) (hm : WeightMatch 𝔪 R M)
    (hoff : ∀ w ∈ S, w ∉ 𝔪.places ∧ star w ∉ 𝔪.places) :
    WeightMatch 𝔪 R (M * (U₀).val.val + T * C) := by
  intro i j w hw
  have h := congrArg (fun c : 𝔸f E ↦ c (star w)) (lifted_off 𝔪 R hπ a b M T C hC j i)
  simpa [weight_mismatch_off 𝔪 R hoff i j w hw,hm i j w hw] using h

end Colmez.Seesaw
