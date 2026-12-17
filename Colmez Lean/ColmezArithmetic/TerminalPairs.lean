import ColmezArithmetic.TerminalCovariance
import ColmezArithmetic.TerminalDeterminant
import ColmezArithmetic.SeparationAuxiliary

/-!
# The product of the two character factors

Each place in the weight half occurs on exactly one of the two
diagonals. The rank twist can only decrease the p-adic norm.
-/
noncomputable section
open New New.IsSplitLevel NumberField Matrix Finset
open scoped Classical
namespace Colmez.Terminal

variable {E : Type} [Field E] [CMType E] {N : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [Λ : IsSplitLevel (weightPlaces E ι) N]
    {M : ℕ} {𝔪 : Modulus E} (u : Auxiliary 𝔪 M) [WeilData E]
    (o H : ℕ) (X : ℕ → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (S : Finset (FinPlace E))

def pairFactor (i : ℕ) : ℂ :=
  let k := Fintype.card (X (2*i + 1) ⊕ Unit)
  (edgeChar (u.μ o H (2*i + 2)).baseChange k
    (Λ.diagN (X (2*i + 2)) (weightPlaces E ι \ S)) : ℂ) *
  (edgeChar (u.μ o H (2*i + 1)).baseChange k (Λ.diagN (X (2*i)) S) : ℂ)

set_option maxHeartbeats 650000 in
theorem pairFactor_norm {b : ℕ} (h : ∀ j ≤ M, o + (2 * j + 1) * H ≤ 2 * b)
    {i : ℕ} (hi : i < M / 2) :
    ‖ι (pairFactor ι u o H X S i)‖ ≤ (N : ℝ) ^ (2 * Fintype.card (InfinitePlace E) * b) := by
  let k := Fintype.card (X (2*i + 1) ⊕ Unit)
  have h₁ := norm_edge_le ι (X (2*i + 2)) (weightPlaces E ι \ S)
    (h (2*i + 2) (by omega)) k (u.μ_weight o H (2*i + 2))
  have h₂ := norm_edge_le ι (X (2*i)) S
    (h (2*i + 1) (by omega)) k (u.μ_weight o H (2*i + 1))
  unfold pairFactor
  rw [map_mul,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  rw [← prod_mul_distrib]
  calc
    _ = ∏ _ : InfinitePlace E, (N : ℝ) ^ (2 * b) := by
      apply prod_congr rfl
      intro τ _
      have hτ : placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ weightPlaces E ι :=
        mem_image.mpr ⟨τ,mem_univ _,rfl⟩
      by_cases hs : placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S <;>
        simp only [mem_sdiff,hτ,hs,not_true_eq_false,not_false_eq_true,true_and,↓reduceIte,
          one_mul,mul_one]
    _ ≤ _ := by rw [prod_const,card_univ,← pow_mul,mul_right_comm 2 b]

end Colmez.Terminal
