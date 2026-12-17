import ColmezArithmetic.SeesawRationalColumn
import ColmezArithmetic.SeesawOuterMap

/-!
# Reassembling the two finite blocks of an outer column
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J X Y : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {ε : I → ℤˣ} {η : J → ℤˣ} (V : Space E I ε) (W : Space E J η)

theorem flip_column (x : I → E) (y : J → E) (d : 𝔸f E) (w : I ⊕ J → 𝔸f E)
    (h₁ : (d * (flipFactor E)⁻¹.val) •
      (V.xFin⁻¹.val *ᵥ fun i ↦ algebraMap E (𝔸f E) (x i)) = w ∘ Sum.inl)
    (h₂ : d • (W.xFin⁻¹.val *ᵥ fun j ↦ algebraMap E (𝔸f E) (y j)) = w ∘ Sum.inr) :
    d • ((flipSum V W).xFin⁻¹.val *ᵥ fun k ↦ algebraMap E (𝔸f E) (Sum.elim x y k)) = w := by
  rw [flip_inv_point,fromBlocks_mulVec]
  simp only [zero_mulVec,add_zero,zero_add,smul_mulVec]
  funext k
  rcases k with i|j
  · rw [mul_smul] at h₁
    exact congrFun h₁ i
  · exact congrFun h₂ j

local notation "T" => X ⊕ Y

theorem flip_embedding (S : Finset (FinPlace E)) (𝔪 : Modulus E) (R : Set Y)
    (M : Matrix (I ⊕ J) T E) (F : ((T → 𝔸f E) × 𝔸f E) →ₗ[𝔸f E] (I ⊕ J → 𝔸f E))
    (h : ∀ j : T, ((((fun _ : X ↦ (flipFactor E).val) ⊕ᵥ (1 : Y → 𝔸f E)) j) *
        outerScale S 𝔪 R j) •
      ((flipSum V W).xFin⁻¹.val *ᵥ fun k ↦ algebraMap E (𝔸f E) (M k j)) = F (Pi.single j 1,0)) :
    (flipSum V W).xFin⁻¹.val * M.map (algebraMap E (𝔸f E)) *
      (flipSum (stdSpace E X) (stdSpace E Y)).xFin.val = scaledEmbedding 𝔪 R F S := by
  rw [flip_std_point,scaledEmbedding]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_diagonal,Matrix.mul_diagonal,outerBasic_apply,← h j,Pi.smul_apply,smul_eq_mul,
    Pi.star_apply]
  have hκ : star (outerScale S 𝔪 R j) * outerScale S 𝔪 R j = 1 := rowMultiplier_norm 𝔪 S R (j,())
  rw [mul_comm (_ * outerScale S 𝔪 R j),mul_assoc,mul_assoc,mul_comm (outerScale S 𝔪 R j),
    hκ,mul_one]
  rfl

omit [WeilData E] [Fintype X] in
theorem rawColumn_scaled₂ {N : E} {n : ℕ} (B : Grading V N X n) (x : X → E) (c : E)
    (d : 𝔸f E) (u : unitary (𝔸f E)) (e : 𝔸f E) (y : X → 𝔸f E) (z : 𝔸f E)
    (hx : ∀ i, d * algebraMap E (𝔸f E) (x i) = e * y i)
    (hc : d * algebraMap E (𝔸f E) c = u.val * (e * z)) :
    d • (V.xFin⁻¹.val *ᵥ fun i ↦ algebraMap E (𝔸f E) (rawColumn B x c i)) =
      e • gradeColumn B u y z :=
  (rawColumn_scaled B x c d u _ _ hx hc).trans (gradeColumn_smul B u y z e)

end Colmez.Seesaw
