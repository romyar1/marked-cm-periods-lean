import ColmezArithmetic.RankStageFrame
import ColmezArithmetic.RankStageMove
import ColmezArithmetic.RankReindexTest

/-!
# A canonical comparison with the standard Bessel indexing

The principal-level test space, the grading and the change of groups
are constructed from the branch and the ordering of the graded basis.
The archimedean separation and the normalization of the generic
character pass to the new coordinates.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Measure
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)
    (F : s.InitialGrading l Y) (D₀ : Filling s.L (s.initialShape hx))

abbrev fillingSign := s.initialSign Y ∘ s.initialIndex hx l Y F

abbrev fillingSpace := ((s.triangle Y).space 0 0).reindex (s.initialIndex hx l Y F).symm rfl

abbrev fillingParam (v : InfinitePlace s.L) : HCParam (s.fillingSign hx l Y F) :=
  (s.triangle Y).param 0 0 v ∘ s.initialIndex hx l Y F

abbrev fillingJ := levelOf (n := (s.initialShape hx).BesselIndex) (place D₀) ⊥

abbrev fillingGrading (hN : D₀.N = l.N) :=
  Relabel.grading (s.initialIndex hx l Y F).symm F (congrArg (Nat.cast : ℕ → s.L) hN)
    (s.initial_shape_length hx)

abbrev fillingTests (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal) :
    TestChange ((s.triangle Y).space 0 0) (s.fillingSpace hx l Y F)
      ((s.triangle Y).kernels 0 0 false)
      (typeKernel (s.fillingParam hx l Y F) (s.fillingSign hx l Y F))
      (s.initialJ hx l hc) (s.fillingJ hx D₀) :=
  Relabel.tests (s.initialIndex hx l Y F).symm _ ((s.triangle Y).param 0 0)
    (s.initial_principal_eq hx l hc D₀ hM hv) rfl

def fillingBessel (hN : D₀.N = l.N) (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal) :
    BesselChange (s.fillingTests hx l hc Y F D₀ hM hv) F
      (s.fillingGrading hx l Y F D₀ hN) :=
  Relabel.bessel (s.initialIndex hx l Y F).symm ((s.triangle Y).param 0 0) F
    (s.initial_principal_eq hx l hc D₀ hM hv) rfl
    (congrArg (Nat.cast : ℕ → s.L) hN) (s.initial_shape_length hx)

theorem filling_generic (hN : D₀.N = l.N) :
    (s.fillingGrading hx l Y F D₀ hN).genericConst = F.genericConst := rfl

include ha in
theorem filling_idempotent :
    IsIdempotentKernel (typeKernel (s.fillingParam hx l Y F) (s.fillingSign hx l Y F)) := by
  let e := s.initialIndex hx l Y F
  have : Nonempty (s.initialShape hx).BesselIndex := (initial_rows_nonempty x).map e.symm
  apply isIdempotentKernel_typeKernel (B := 0)
  intro v
  have hg := ((s.lower_matches hx Y ha).horiz 0 0 (m_pos x) v).hasGap_left
  refine ⟨hg.injective.comp e.injective, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Fintype.card_congr e]
    exact hg.parity (e i)
  · refine le_trans ?_ (hg.gap (e i) (e j) hij)
    unfold gapThreshold
    rw [Fintype.card_congr e, add_zero]
    gcongr
    exact Nat.le_add_right _ _

end Colmez.ChosenBottom.Stage
