import ColmezArithmetic.RankInitial
import ColmezArithmetic.RankSigns
import New.Spanning.Bessel.LargeFunction
import New.UpperBound.Seesaw.AdmissibleCombinations

/-!
# The initial signature and the real Bessel frame

Exactly the odd indices of the alternating tail are negative. The
unitary diagonalization of the graded string therefore supplies a
sign frame. We allow an arbitrary nonempty compact index set by
separating one of its coordinates.
-/

noncomputable section
open New New.Exchange New.DiscreteSeries Fintype Matrix
open scoped Classical

namespace Colmez.RankChain

private theorem negative (i : ℕ) : (-1 : ℤˣ)^i = -1 ↔ i % 2 = 1 := by
  rw [← Nat.odd_iff, ← Units.val_inj, Units.val_pow_eq_pow_val]
  exact neg_one_pow_eq_neg_one_iff_odd (R := ℤ) (by decide)

theorem tail_count (m : ℕ) : negCount (fun i : Fin m ↦ (-1 : ℤˣ)^i.val) = m / 2 := by
  let e : {i : Fin m // (-1 : ℤˣ)^i.val = -1} ≃ Fin (m / 2) :=
    { toFun := fun i ↦ ⟨i.val.val / 2, by have := (negative _).mp i.prop; omega⟩
      invFun := fun j ↦ ⟨⟨2 * j.val + 1, by omega⟩, (negative _).mpr (by simp)⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := (negative _).mp i.prop; simp; omega))
      right_inv := fun j ↦ Fin.ext (by simp; omega) }
  exact (card_congr e).trans (card_fin _)

theorem initial_count (k m : ℕ) : negCount (originSign (label (k := k) (M := m)) 0) = m / 2 := by
  have he : originSign (label (k := k) (M := m)) 0 =
      (1 : Fin (k-1) → ℤˣ) ⊕ᵥ (fun i : Fin m ↦ (-1 : ℤˣ)^i.val) := by
    funext x
    cases x <;> simp [originSign, label]
  rw [he, negCount_sumElim, negCount_one, zero_add, tail_count]

theorem reindex_count {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (u : ι → ℤˣ) :
    negCount (u ∘ e) = negCount u :=
  card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)

private theorem change_compact {ι X X' : Type} [DecidableEq X] [DecidableEq X']
    {n : ℕ} (e : X ⊕ Fin n ≃ ι) (f : X' ≃ X) :
    gradedGram ((Equiv.sumCongr f (Equiv.refl (Fin n))).trans e) (1 : ℂ) = gradedGram e 1 := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [gradedGram, gradedBlocks, Matrix.one_apply]

theorem exists_unitary_frame (𝔰 : Shape) (ε : 𝔰.BesselIndex → ℤˣ)
    (e : 𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex)
    (hG : gradedGram e (1 : ℂ) = 𝔰.J₁) (hε : negCount ε = 𝔰.ϱ + 1) :
    Nonempty (UnitarySignFrame 𝔰 ε) := by
  have : Nonempty 𝔰.κ := ⟨𝔰.k₀⟩
  let f : Fin (card 𝔰.κ - 1) ⊕ Unit ≃ 𝔰.κ :=
    Fintype.equivOfCardEq (by rw [card_sum, card_fin, card_unit]; have := card_pos (α := 𝔰.κ); omega)
  obtain ⟨p,hp,hu⟩ := Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix
    ((Equiv.sumCongr f (Equiv.refl _)).trans e) (RingHom.id ℂ) (N := 1)
    one_pos (ε := ε) (by omega)
  refine ⟨{ matrix := (.mkOfMulEqOne _ _ (hu rfl))⁻¹
            gram_eq := ?_
            mem_unitary := ⟨hu rfl, Units.inv_mul _⟩ }⟩
  rw [Nat.cast_one, change_compact, hG] at hp
  exact hp

end Colmez.RankChain
