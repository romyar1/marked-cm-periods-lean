import ColmezArithmetic.SeesawFrameMatch

/-!
# The support test on the two outer rows

The source coordinates always remain in the first block. A target
coordinate goes to the first block precisely when it belongs to the
set of rows scaled by the auxiliary ratio. The middle tensor factor
can be arbitrary.
-/
noncomputable section
open New New.Space New.Weil New.Seesaw NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K I' J' K' : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (R : Set K)

structure RowBlocks (A : Matrix (I' ⊕ K') (I ⊕ K) (𝔸f E)) : Prop where
  source : ∀ (k : K') (i : I), A (.inr k) (.inl i) = 0
  target : ∀ (i : I') (k : K), k ∉ R → A (.inl i) (.inr k) = 0
  scaled : ∀ (k : K') (b : K), b ∈ R → A (.inr k) (.inr b) = 0

theorem RowBlocks.matching {A : Matrix (I' ⊕ K') (I ⊕ K) (𝔸f E)} (hA : RowBlocks R A)
    (T : Matrix J J' (𝔸f E)) : WeightMatch 𝔪 R (A ⊗ₖ Tᵀ) := by
  rintro ⟨i|k,j⟩ ⟨a|b,l⟩ w hw
  · exact (hw rfl).elim
  · change (A (.inr b) (.inl i) * T j l) (star w) = 0
    simp [hA.source]
  · by_cases hk : k ∈ R
    · exact (hw (by simp [awayWeight,sideWeight,hk])).elim
    · change (A (.inl a) (.inr k) * T j l) (star w) = 0
      simp [hA.target _ _ hk]
  · by_cases hk : k ∈ R
    · change (A (.inr b) (.inr k) * T j l) (star w) = 0
      simp [hA.scaled _ _ hk]
    · exact (hw (by simp [awayWeight,sideWeight,hk])).elim

theorem RowBlocks.diagonal (A : Matrix I' I (𝔸f E)) (B : Matrix K' K (𝔸f E)) :
    RowBlocks ∅ (fromBlocks A 0 0 B) := by
  constructor <;> simp

theorem RowBlocks.last (A : Matrix I' I (𝔸f E)) (B : Matrix K' K (𝔸f E))
    (C : Matrix I' K (𝔸f E)) (k : K) (hB : ∀ j, B j k = 0)
    (hC : ∀ j i, i ≠ k → C j i = 0) :
    RowBlocks {k} (fromBlocks A C 0 B) := by
  constructor <;> simp [hB]
  exact hC

end Colmez.Seesaw
