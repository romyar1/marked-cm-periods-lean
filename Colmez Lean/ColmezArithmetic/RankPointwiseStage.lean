import ColmezArithmetic.RankKernelMove
import ColmezArithmetic.RankRationalRelabel
import ColmezArithmetic.RankRealGap
import ColmezArithmetic.RankBesselTests
import ColmezArithmetic.RankStageRelabel

/-!
# Evaluation of the initial series from standard-coordinate periods

The marked gap supplies the required cusp estimate on the reindexed
space. A weak identity on that space then evaluates the original
rational kernel series with one explicit positive scaling factor.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Fintype
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x) (F : s.InitialGrading l Y)
    (D₀ : Filling s.L (s.initialShape hx)) (hN : D₀.N = l.N)
    (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal)

abbrev fillingKernel := typeKernel (s.fillingParam hx l Y F) (s.fillingSign hx l Y F)

abbrev fillingPrincipal := levelSpace ((s.fillingSpace hx l Y F).formRep (s.fillingKernel hx l Y F))
  (s.fillingJ hx D₀)

include ha in
theorem filling_cusp :
    IsCuspKernel (13 * card (s.initialShape hx).BesselIndex ^ 3) (s.fillingKernel hx l Y F) := by
  have : Nonempty (s.initialShape hx).BesselIndex := (initial_rows_nonempty x).map
    (s.initialIndex hx l Y F).symm
  apply isCuspKernel_typeKernel
  intro v
  apply (s.filling_gap hx l Y ha F v).mono
  rw [show card (s.initialShape hx).BesselIndex = R x from s.shape_r hx]
  have hr : 13 ≤ R x := le_trans (by have := ha.large; omega) ha.bessel_rank_min
  unfold gapThreshold
  apply Nat.add_le_add_left
  calc
    _ ≤ R x ^ 4 * R x ^ 3 :=
      Nat.mul_le_mul_right _ (hr.trans (Nat.le_self_pow (by decide) _))
    _ = R x ^ 7 := (pow_add _ 4 3).symm

def pointFactor (hN : D₀.N = l.N) : ℝ :=
  volume.real (s.fillingJ hx D₀ : Set (Gf s.L (s.initialShape hx).BesselIndex)) *
    besselRatio F (s.fillingGrading hx l Y F D₀ hN)

theorem pointFactor_pos : 0 < s.pointFactor hx l Y F D₀ hN :=
  mul_pos (measureReal_pos_of_isLevel _) (besselRatio_pos _ _)

local notation "D₁" => s.fillingTests hx l hc Y F D₀ hM hv

include ha in
set_option maxHeartbeats 1300000 in
theorem pointwise_stage (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y))
    (φ : AlgForm (Rows x 0) (s.diagram hx).input ((s.diagram hx).sourceTwist 0))
    (y : s.fillingPrincipal hx l Y F D₀)
    (hp : ∀ w : s.fillingPrincipal hx l Y F D₀, ⟪w,y⟫_ℂ =
      let F' := s.fillingGrading hx l Y F D₀ hN
      ∫ r : F'.besselGroup, F'.sourceFn t₀ φ r *
        star (w.val (r.val * ((D₁).arch g,1))) ∂F'.besselMeasure)
    (z : G s.L (s.initialSign Y)) :
    besselSeries F t₀ (g,1) ((s.triangle Y).kernels 0 0 false) (s.initialJ hx l hc) φ z =
      (s.pointFactor hx l Y F D₀ hN : ℂ) * y.val ((D₁).map z) := by
  have : Nonempty (s.initialShape hx).BesselIndex := (initial_rows_nonempty x).map
    (s.initialIndex hx l Y F).symm
  have hcusp := s.filling_cusp hx l Y ha F
  have : Module.Finite ℂ (s.fillingPrincipal hx l Y F D₀) :=
    (s.fillingSpace hx l Y F).finite_levelSpace hcusp ⟨s.fillingJ hx D₀,IsLevel.isOpen⟩
  rw [pointFactor, Complex.ofReal_mul]
  refine pointwise_of_weak (s.fillingBessel hx l hc Y F D₀ hN hM hv)
    (by exact ⟨_,rfl⟩) hcusp ?_ t₀ φ g y hp z
  intro u v
  have he := Relabel.rationalKernel_eq (s.initialIndex hx l Y F).symm
    ((s.triangle Y).space 0 0) (place D₀) ((s.triangle Y).param 0 0) u v
  rw [← s.initial_principal_eq hx l hc D₀ hM hv] at he
  exact he

end Colmez.ChosenBottom.Stage
