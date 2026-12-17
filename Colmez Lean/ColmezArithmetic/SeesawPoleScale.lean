import ColmezArithmetic.SeesawMarkedNeighbour

/-!
# Integrality and divisibility in the two marked rows

The terminal idele has norm the rational prime. On the chosen
half the product of the prime and the conjugate inverse is
integral. On its conjugate the same identity clears the unique pole.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix Valued
open scoped Classical
namespace Colmez.Seesaw
variable {E : Type} [Field E] [CMType E] {N : ℕ} {S : Finset (FinPlace E)}
    {π : (𝔸f E)ˣ} (hπ : IsSplitSquarefree S (N : E) π)
local notation "p" => idem (S : Set (FinPlace E))
local notation "q" => star (idem (S : Set (FinPlace E)))
local notation "e" => terminalIdem S

include hπ

theorem scale_parts : p*p = p ∧ q*q = q ∧ p*q = 0 ∧ e = p+q := by
  have h : (S : Set (FinPlace E)).IsConjDisjoint := Set.disjoint_left.mpr hπ.star_notMem
  exact ⟨idem_mul_self _,by rw [← star_mul',idem_mul_self],idem_mul_star h,
    idem_conjClosure_eq_add_star h⟩

theorem scale_integral : π.val ∈ Ô E ∧ p * star π⁻¹.val ∈ Ô E := by
  refine ⟨mem_Ô.mpr (fun w ↦ ?_),?_⟩
  · rw [hπ.v_apply]
    split
    · exact (WithZero.exp_le_exp.mpr (by simp)).trans_eq WithZero.exp_zero
    · exact le_rfl
  · rw [idem_mul_mem_Ô]
    intro w hw
    rw [v_star_apply]
    simp [idele_inv_apply_and_ne_zero,hπ.v_apply,hπ.star_notMem w hw]

theorem scale_norm : (N : 𝔸f E) = π.val * star π.val := by
  simpa using hπ.algebraMap_eq_mul_star

theorem scale_product : (N : 𝔸f E) * star π⁻¹.val = π.val := by
  rw [scale_norm hπ,mul_assoc,← star_mul',Units.mul_inv,star_one,mul_one]

theorem scale_multiple : (N : 𝔸f E) * axisScale S π ∈ Ô E := by
  have hi := (scale_integral hπ).1
  have hq : q ∈ Ô E := star_mem_Ô (idem_mem_Ô _)
  have h : (N : 𝔸f E) * axisScale S π =
      N * p * (π.val - 1) + q * (π.val - N) := by
    unfold axisScale
    rw [mul_add,← mul_assoc,mul_left_comm (N : 𝔸f E) q,mul_sub (N : 𝔸f E),
      scale_product hπ,mul_one]
  rw [h]
  exact add_mem (mul_mem (mul_mem (natCast_mem _ _) (idem_mem_Ô _)) (sub_mem hi (one_mem _)))
    (mul_mem hq (sub_mem hi (natCast_mem _ _)))

end Colmez.Seesaw
