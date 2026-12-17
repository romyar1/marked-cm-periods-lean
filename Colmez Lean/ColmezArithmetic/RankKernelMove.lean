import ColmezArithmetic.RankBesselSeries
import ColmezArithmetic.RankBesselMove

/-!
# Pointwise transport of the weak Bessel identity

A test vector representing evaluation at a prescribed adelic point
turns the weak identity on the second space into a pointwise formula
on the first. The multiplier is the level volume on the second space
times the ratio of the two Bessel quotient volumes.
-/
noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Fintype
open scoped Classical InnerProductSpace
namespace Colmez.RankChain

variable {E ι ι' X I : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
    {a : GInf E ε → ℂ} {a' : GInf E ε' → ℂ}
    {J : Subgroup (Gf E ι)} {J' : Subgroup (Gf E ι')}

theorem evaluation_test [Fintype I] (b : OrthonormalBasis I ℂ (levelSpace (V.formRep a) J))
    (x : G E ε) :
    ∃ w : levelSpace (V.formRep a) J,
      (∀ h, star (w.val h) = spectralKernel a J b h x) ∧
      ∀ y : levelSpace (V.formRep a) J, ⟪w,y⟫_ℂ = y.val x := by
  let ev (g : G E ε) : levelSpace (V.formRep a) J →ₗ[ℂ] ℂ :=
    { toFun y := y.val g, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let w := ∑ i, star (ev x (b i)) • b i
  refine ⟨w,fun h ↦ ?_,fun y ↦ ?_⟩
  · change star (ev h w) = ∑ i, star (ev h (b i)) * ev x (b i)
    simp only [w, map_sum, map_smul, smul_eq_mul, star_sum, star_mul, star_star]
  · change ⟪w,y⟫_ℂ = ev x y
    have hmul (i : I) : ⟪star (ev x (b i)) • b i,y⟫_ℂ = ⟪b i,y⟫_ℂ * ev x (b i) := by
      refine (inner_smul_left (b i) y (star (ev x (b i)))).trans ?_
      rw [← Complex.star_def, star_star, mul_comm]
    simpa only [w, sum_inner, hmul, map_sum, map_smul, smul_eq_mul] using
      congrArg (ev x) (b.sum_repr' y)

variable [WeilData E] {N N' : E} {s s' : ℕ}
    {D : TestChange V V' a a' J J'} {Y : Grading V N X s} {Y' : Grading V' N' X s'}
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    [IsLevel J] [IsLevel J'] [Nonempty ι']
    [FiniteDimensional ℂ (levelSpace (V'.formRep a') J')]

set_option maxHeartbeats 850000 in
theorem pointwise_of_weak (C : BesselChange D Y Y') (hs : Odd s')
    (ha : IsCuspKernel (13 * card ι' ^ 3) a')
    (hr : ∀ h x, rationalKernel a' J' V' (D.map h) (D.map x) = rationalKernel a J V h x)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm X κ e) (g : GInf E ε)
    (y : levelSpace (V'.formRep a') J')
    (hp : ∀ w : levelSpace (V'.formRep a') J', ⟪w,y⟫_ℂ =
      ∫ r : Y'.besselGroup, Y'.sourceFn t φ r *
        star (w.val (r.val * (D.arch g,1))) ∂Y'.besselMeasure)
    (x : G E ε) :
    besselSeries Y t (g,1) a J φ x =
      (volume.real (J' : Set (Gf E ι')) : ℂ) * (besselRatio Y Y' : ℂ) * y.val (D.map x) := by
  let b := stdOrthonormalBasis ℂ (levelSpace (V'.formRep a') J')
  obtain ⟨w,hw,he⟩ := evaluation_test b (D.map x)
  rw [← he y, hp, mul_assoc, ← C.period t φ hs g w, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [← hr, rationalKernel_eq_sum a' J' ha b, TestChange.pull_apply, hw, mul_left_comm]

end Colmez.RankChain
