import ColmezArithmetic.RankStageSteep

/-!
# A unitary sign frame for the actual filling

The graded basis orders the two hyperbolic halves in opposite
directions. The middle string vector has index ϱ and norm −1.
This verifies the Gram matrix for the basis already used in the
principal-level comparison.
-/

noncomputable section
open New New.Exchange New.DiscreteSeries NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.RankChain

set_option maxHeartbeats 800000 in
theorem split_graded (𝔰 : Shape) (e : 𝔰.κ ⊕ Fin (2*𝔰.ϱ+1) ≃ 𝔰.BesselIndex)
    (ha : ∀ a, e.symm (.inl a) = .inr ⟨a.val, by omega⟩)
    (hx : ∀ i, e.symm (.inr (.inl (.inl i))) = .inl i)
    (hz : ∀ i, e.symm (.inr (.inl (.inr i))) = .inr ⟨𝔰.ϱ, by omega⟩)
    (hb : ∀ b, e.symm (.inr (.inr b)) = .inr ⟨2*𝔰.ϱ-b.val, by omega⟩) :
    gradedGram e (1 : ℂ) = 𝔰.J₁ := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with a | ((i | i) | b) <;> rcases j with c | ((j | j) | d) <;>
    simp [gradedGram, gradedBlocks, ha, hx, hz, hb, Shape.J₁, Shape.middleGram, Shape.Form.splitGram, Floors.hyperbolicGram,
      Fin.rev, Matrix.one_apply, Fin.ext_iff] <;> grind

end Colmez.RankChain

namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) [WeilData s.L]
    (Y : s.Lower) (F : s.InitialGrading l Y)

def fillingIndex : (s.initialShape hx).κ ⊕ Fin (2 * (s.initialShape hx).ϱ + 1) ≃
    (s.initialShape hx).BesselIndex :=
  ((Equiv.sumCongr (Equiv.refl (Rows x 0)) (finCongr (s.initial_shape_length hx))).trans
    F.indexEquiv).trans (s.initialIndex hx l Y F).symm

private theorem cancelIndex {A B C : Type} (e : A ≃ B) (f : A ≃ C) :
    e.trans (f.symm.trans e).symm = f := by
  ext i
  simp

theorem filling_split_gram : gradedGram (s.fillingIndex hx l Y F) (1 : ℂ) =
    (s.initialShape hx).J₁ := by
  rw [fillingIndex, initialIndex]
  erw [cancelIndex]
  apply split_graded <;> intro i <;> rfl

theorem filling_sign_count : negCount (s.fillingSign hx l Y F) = (s.initialShape hx).ϱ + 1 := by
  rw [fillingSign, reindex_count]
  change negCount (originSign (RankChain.label (k := k x) (M := m x)) 0) = _
  rw [initial_count]
  have := s.filling_length hx
  omega

@[instance_reducible] def fillingFrame : UnitarySignFrame (s.initialShape hx) (s.fillingSign hx l Y F) :=
  Classical.choice (exists_unitary_frame _ _ _ (s.filling_split_gram hx l Y F)
    (s.filling_sign_count hx l Y F))

end Colmez.ChosenBottom.Stage
