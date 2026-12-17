import ColmezArithmetic.SeesawEvenRows

/-!
# Gluing one column of an odd graded lattice

The coordinates are the original definite coordinates and a single
specified entry in the middle of the string. The lattice calculation
in odd_coordinates adapts Axiom Math, New/UpperBound/Seesaw/AdmissibleEvaluation.lean,
revision c578e9b1, Apache 2.0.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField Matrix New.Exchange
open scoped Classical
namespace Colmez.Seesaw
open RankFilling

private lemma odd_coordinates {E n n₀ : Type} [Fintype n] [Field E] [CMType E]
    [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    {s : n → ℤˣ} {N : E} {m : ℕ} {a π β : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {V : Space E n s}
    {Y : Grading V N (n₀ ⊕ Unit) m} (hL : Y.SpansLattice a π u β) (hm : Odd m) {x : n₀ ⊕ Unit → 𝔸f E}
    {c : 𝔸f E} (hx_int : ∀ i : n₀, x (Sum.inl i) ∈ Ô E)
    (hx_last : star (π : 𝔸f E) * x (Sum.inr ()) ∈ Ô E)
    (hc : c ∈ Ô E) {vec : n → 𝔸f E}
    (h_gradeZero : ∀ i : n₀ ⊕ Unit, vec (Y.indexEquiv (Sum.inl i)) = x i)
    (h_string : ∀ b : Fin m, vec (Y.indexEquiv (Sum.inr b)) =
      if 2 * b.val + 1 = m then u * (↑π⁻¹ * x (Sum.inr ()) + c) else 0) :
    V.xFin⁻¹.val *ᵥ vec ∈ stdLattice E n := by
  obtain ⟨k, hk, h_point⟩ : ∃ k ∈ intGL n (Ô E),
      V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u β * k.val := hL
  -- The coordinates of `vec` in `gradedLatticeBasis`: `x` on `n₀`, `π̄ * x e` at the glue vector,
  -- `c` at the middle vector of the string, and `0` elsewhere.
  let y : (n₀ ⊕ Unit) ⊕ Fin m → 𝔸f E :=
    (x ∘ Sum.inl ⊕ᵥ fun _ ↦ star (π : 𝔸f E) * x (Sum.inr ())) ⊕ᵥ
      fun b ↦ if 2 * b.val + 1 = m then c else 0
  have hy_int : y ∘ Y.indexEquiv.symm ∈ stdLattice E n := fun j ↦ by
    obtain ⟨(i | i) | b, rfl⟩ := Y.indexEquiv.surjective j <;>
      simp [y, hx_int, hx_last, hc, ite_mem]
  have h_cancel : star (↑π⁻¹ : 𝔸f E) * star (π : 𝔸f E) = 1 := by simp [← star_mul]
  have h_basis : vec = gradedLatticeBasis Y.indexEquiv a π u β *ᵥ (y ∘ Y.indexEquiv.symm) := by
    funext j
    obtain ⟨i, rfl⟩ := Y.indexEquiv.surjective j
    simp only [gradedLatticeBasis, ite_eq_left hm, reindex_apply, submatrix_mulVec_equiv]
    rcases i with (i | i) | b
    · simp [y, h_gradeZero, fromBlocks_mulVec, mulVec_diagonal]
    · simp [y, h_gradeZero, fromBlocks_mulVec, mulVec_diagonal, ← mul_assoc, h_cancel]
    · -- Only the middle vector of the string is fixed by the reversal, and there the glue vector
      -- contributes `u (π̄ π)⁻¹ π̄ x e = u π⁻¹ x e` while `β^(-n) = 1`.
      have h_middle : b = b.rev ↔ 2 * b.val + 1 = m := by grind
      have h_glue : (u : 𝔸f E) * (↑π⁻¹ * star (↑π⁻¹ : 𝔸f E)) * (star (π : 𝔸f E) * x (Sum.inr ())) =
          u * (↑π⁻¹ * x (Sum.inr ())) := by
        linear_combination u * ↑π⁻¹ * x (Sum.inr ()) * h_cancel
      by_cases hb : 2 * b.val + 1 = m
      · simp [y, h_string, fromBlocks_mulVec, h_middle, hb, mul_add, h_glue,
          mulVec, dotProduct]
        rw [Finset.sum_eq_single b]
        · simp [hb, stringDefectExp_eq_zero_of_eq_rev (h_middle.2 hb)]
        · intro i _ hib; simp [Ne.symm hib]
        · simp
      · simp [y, h_string, fromBlocks_mulVec, mulVec_diagonal, hb]
        simp [mulVec, dotProduct, h_middle, hb]
  -- The point of `V` is `gradedLatticeBasis * k` with `k` integral and integrally invertible.
  have h_inv : V.xFin⁻¹.val * gradedLatticeBasis Y.indexEquiv a π u β = k⁻¹.val := by
    rw [Units.inv_mul_eq_iff_eq_mul, Units.eq_mul_inv_iff_mul_eq, h_point]
  rw [h_basis, mulVec_mulVec, h_inv]
  exact IsIntMatrix.mulVec (mem_intGL.1 hk).2 hy_int


variable {E J Y T : Type} [Field E] [CMType E]
    [Fintype J] [DecidableEq J] [DecidableEq Y] [DecidableEq T] [Fintype T]
    {η : J → ℤˣ} {W : Space E J η} {N : E} {q : ℕ} (B : Grading W N Y q) (f : T ⊕ Unit ≃ Y)

def gradeColumn (u : unitary (𝔸f E)) (x : Y → 𝔸f E) (c : 𝔸f E) : J → 𝔸f E :=
  W.xFin⁻¹.val *ᵥ ((x ⊕ᵥ fun b : Fin q ↦ if 2*b.val+1 = q then u.val * c else 0) ∘ B.indexEquiv.symm)

theorem gradeColumn_integral {a π d : (𝔸f E)ˣ} {u : unitary (𝔸f E)}
    (hL : (markedGrade B f).SpansLattice a π u d) (ho : Odd q)
    (x : Y → 𝔸f E) (c : 𝔸f E)
    (hx : ∀ i ≠ f (.inr ()), x i ∈ Ô E) (hx' : star π.val * x (f (.inr ())) ∈ Ô E)
    (hc : c - π⁻¹.val * x (f (.inr ())) ∈ Ô E) :
    gradeColumn B u x c ∈ stdLattice E J := by
  refine odd_coordinates hL ho (x := x ∘ f) (fun i ↦ hx _ (by simp)) hx' hc ?_ ?_
  · intro i
    simp [markedGrade]
  · intro b
    simp [markedGrade]

end Colmez.Seesaw
