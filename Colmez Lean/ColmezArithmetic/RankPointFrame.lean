import ColmezArithmetic.RankFiniteReal
import ColmezArithmetic.RankFittedPoint
import ColmezArithmetic.RankRelabelFrame

/-!
# The full frame of the marked initial point

The grading gives the rational Gram matrix and orthonormalization
gives the finite point. Together these determine compatible rational,
real and finite maps in the lower row's original indexing.
-/
noncomputable section
open New New.Space New.Shape NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.RankFilling

set_option maxHeartbeats 650000 in
theorem rational_gram {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (e : 𝔰.κ ⊕ Fin (2*𝔰.ϱ+1) ≃ 𝔰.BesselIndex)
    (ha : ∀ a, e.symm (.inl a) = .inr ⟨a.val, by omega⟩)
    (hx : ∀ i, e.symm (.inr (.inl (.inl i))) = .inl i)
    (hz : ∀ i, e.symm (.inr (.inl (.inr i))) = .inr ⟨𝔰.ϱ, by omega⟩)
    (hb : ∀ b, e.symm (.inr (.inr b)) = .inr ⟨2*𝔰.ϱ-b.val, by omega⟩) :
    gradedGram e (S.N : E) = S.ratGram := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with a | ((i | i) | b) <;> rcases j with c | ((j | j) | d) <;>
    simp [gradedGram, gradedBlocks, ha, hx, hz, hb, Shape.middleGram, Shape.Form.splitGram,
      Floors.hyperbolicGram, Fin.rev, Matrix.one_apply, Fin.ext_iff] <;> grind

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (η : unitary (𝔸f s.L))
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

local notation "D₀" => s.fillingData hx l hc h B

private theorem cancelGram {A B C : Type} (d : A ≃ B) (f : A ≃ C) :
    d.trans (f.symm.trans d).symm = f := by
  ext i
  simp

set_option maxHeartbeats 850000 in
theorem fillingData_ratGram : (s.fillingSpace hx l Y F).J = (D₀).ratGram := by
  refine (s.fillingGrading hx l Y F D₀ rfl).gram_eq.trans ?_
  change gradedGram (s.fillingIndex hx l Y F) ((D₀).N : s.L) = _
  rw [fillingIndex, initialIndex]
  erw [cancelGram]
  apply rational_gram <;> intro i <;> rfl

set_option maxHeartbeats 1200000 in
theorem fillingData_positioned (hp : s.InitialPoint hx l hc η Y F) :
    Positioned D₀ (s.fillingSpace hx l Y F) (scalarFin (Rows x 0) η)⁻¹ :=
  ⟨s.fillingData_ratGram hx l hc h Y F B, s.fillingData_point hx l hc h Y F η B hp⟩

set_option maxHeartbeats 1500000 in
def pointFrame (hp : s.InitialPoint hx l hc η Y F) :
    Frame D₀ ((s.triangle Y).space 0 0) (s.initialIndex hx l Y F) :=
  letI := s.fillingFrame hx l Y F
  originalFrame ((s.triangle Y).space 0 0) (s.initialIndex hx l Y F).symm
    (s.fillingData_positioned hx l hc h Y F η B hp).frame

end Colmez.ChosenBottom.Stage
