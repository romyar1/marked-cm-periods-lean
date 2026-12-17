import ColmezArithmetic.SeesawPoleScale

/-!
# Scaling the target rows at the auxiliary level

The quotient of the generator by its conjugate has norm one. Cutting
out the terminal places leaves both marked rows unchanged there.
The denominator on a scaled target row becomes the source denominator.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] (𝔪 : Modulus E) (S : Finset (FinPlace E))
    (R : Set K)

local notation "e" => terminalIdem S
local notation "β" => 𝔪.generator.val
local notation "W" => PairCells I J K

def auxRatio : 𝔸f E := β * star 𝔪.generator⁻¹.val

theorem auxRatio_cancel : star β * auxRatio 𝔪 = β := by
  rw [auxRatio,mul_left_comm,← star_mul',Units.mul_inv,star_one,mul_one]

theorem auxRatio_norm : star (auxRatio 𝔪) * auxRatio 𝔪 = 1 := by
  rw [auxRatio,star_mul',star_star]
  change star β * 𝔪.generator⁻¹.val * auxRatio 𝔪 = 1
  rw [mul_comm (star _),mul_assoc,auxRatio_cancel,Units.inv_mul]

def targetScale : 𝔸f E := e + (1-e) * auxRatio 𝔪

theorem targetScale_norm : star (targetScale 𝔪 S) * targetScale 𝔪 S = 1 := by
  have he : e * e = e := idem_mul_self _
  have hs : star e = e := by simp [terminalIdem]
  have hm := auxRatio_norm 𝔪
  unfold targetScale
  rw [star_add,star_mul',star_sub,star_one,hs]
  grind

def rowMultiplier (i : W) : 𝔸f E :=
  Sum.elim (fun _ ↦ 1) (fun k ↦ if k ∈ R then targetScale 𝔪 S else 1) i.1

theorem rowMultiplier_norm (i : W) : star (rowMultiplier 𝔪 S R i) * rowMultiplier 𝔪 S R i = 1 := by
  obtain ⟨i|k,j⟩ := i
  · simp [rowMultiplier]
  · by_cases hk : k ∈ R <;> simp [rowMultiplier,hk,targetScale_norm]

theorem rowMultiplier_terminal (i : W) : e * rowMultiplier 𝔪 S R i = e := by
  obtain ⟨i|k,j⟩ := i
  · simp [rowMultiplier]
  · by_cases hk : k ∈ R
    · simp only [rowMultiplier,Sum.elim_inr,hk,ite_true,targetScale]
      have he : e * e = e := idem_mul_self _
      grind
    · simp [rowMultiplier,hk]

def awayWeight (i : W) : 𝔸f E :=
  Sum.elim (fun _ ↦ β) (fun k ↦ if k ∈ R then β else star β) i.1

theorem awayWeight_mem (i : W) : awayWeight 𝔪 R i ∈ Ô E := by
  obtain ⟨i|k,j⟩ := i
  · exact 𝔪.generator_mem
  · by_cases hk : k ∈ R
    · simpa [awayWeight,hk] using 𝔪.generator_mem
    · simpa [awayWeight,hk] using star_mem_Ô 𝔪.generator_mem

theorem rowMultiplier_weight (i : W) :
    sideWeight 𝔪 i * (1-e) * rowMultiplier 𝔪 S R i = awayWeight 𝔪 R i * (1-e) := by
  obtain ⟨i|k,j⟩ := i
  · simp [sideWeight,rowMultiplier,awayWeight]
  · by_cases hk : k ∈ R
    · simp only [sideWeight,rowMultiplier,awayWeight,Sum.elim_inr,hk,ite_true,targetScale]
      have he : e * e = e := idem_mul_self _
      have hm := auxRatio_cancel 𝔪
      grind
    · simp [sideWeight,rowMultiplier,awayWeight,hk]

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

def diagonalScale : Gf E W :=
  U.of isUnit_one (diagonal (rowMultiplier 𝔪 S R)) (by simp [rowMultiplier_norm])

end Colmez.Seesaw
