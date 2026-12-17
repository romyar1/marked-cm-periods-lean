import ColmezArithmetic.RankGram
import ColmezArithmetic.RankPeriod

/-!
# Transport of the Gram estimate by testing against forms

It is enough to lift each test function, with no metric condition on
that lift. The lifted coefficients force the fitted operator to factor
through the stage operator. Its factor map and the adjoint defined by
Riesz representation then transport every translated coefficient.
-/

noncomputable section
open Module
open scoped InnerProductSpace

namespace Colmez.RankBessel

variable {X H W : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {A : X →ₗ[ℂ] H} {B : X →ₗ[ℂ] W} {b : ℝ}

omit [FiniteDimensional ℂ X] in
theorem factor_of_tests (h : ∀ w : W, ∃ y : H, ∀ x : X, ⟪y,A x⟫_ℂ = ⟪w,B x⟫_ℂ) :
    ∃ L : H →ₗ[ℂ] W, ∀ x, L (A x) = B x := by
  obtain ⟨j,hj⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := (B.comp j).exists_extend
  refine ⟨L,fun x ↦ ?_⟩
  have hx : A (j (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hj (A.rangeRestrict x))
  refine (LinearMap.congr_fun hL (A.rangeRestrict x)).trans ?_
  apply ext_inner_left ℂ
  intro w
  obtain ⟨y,hy⟩ := h w
  rw [LinearMap.comp_apply, ← hy, hx, hy]

variable [FiniteDimensional ℂ H]

def readTest (L : H →ₗ[ℂ] W) : W →ₗ[ℂ] H :=
  RankChain.riesz <| LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun w y ↦ ⟪L y,w⟫_ℂ)
    (fun _ _ _ ↦ inner_add_right ..) (fun _ _ _ ↦ inner_smul_right ..)
    (fun _ _ _ ↦ by rw [map_add, inner_add_left])
    (fun _ _ _ ↦ by rw [map_smul, inner_smul_left]; rfl)

theorem readTest_inner (L : H →ₗ[ℂ] W) (w : W) (y : H) :
    ⟪y,readTest L w⟫_ℂ = ⟪L y,w⟫_ℂ := RankChain.inner_riesz _ w y

attribute [local instance] MixedGram.indices

def MixedGram.of_factor (g : MixedGram B b) (L : H →ₗ[ℂ] W) (h : ∀ x, L (A x) = B x) :
    MixedGram A b where
  I := g.I
  basis := g.basis
  G := g.G
  subgroup := g.subgroup
  neighborhood := g.neighborhood
  inhabited := g.inhabited
  subset := g.subset
  R p := (readTest L).comp ((g.R p).comp L)
  r := g.r
  unitary := g.unitary
  estimate := by
    simp only [LinearMap.comp_apply, readTest_inner, h]
    exact g.estimate

def MixedGram.of_tests (g : MixedGram B b)
    (h : ∀ w : W, ∃ y : H, ∀ x : X, ⟪y,A x⟫_ℂ = ⟪w,B x⟫_ℂ) :
    MixedGram A b :=
  g.of_factor (factor_of_tests h).choose (factor_of_tests h).choose_spec

end Colmez.RankBessel
