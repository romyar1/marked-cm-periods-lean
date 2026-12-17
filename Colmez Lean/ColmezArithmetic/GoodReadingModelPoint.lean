import ColmezArithmetic.GoodModelRadius
import ColmezArithmetic.GoodReadingTangent
import ColmezArithmetic.GoodReadingCenter
import ColmezArithmetic.GoodReadingDouble

/-!
# Center, structure and doubling of the complex point of the chosen model
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Ordinary Local.SmoothChart Local.FrameReading Local.SeriesPoint HodgeChart
  CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

/-- The complex formal point of this integral model in the Lie variables. -/
def modelPoint : Spec (of (MvPowerSeries I ℂ)) ⟶ B.C.A.left :=
  (transported ξ (s.modelParameters M B p ι e).zero
    (B.C.integralOrigin p ι).affine.universal).left

omit [IsGalois ℚ K] in
theorem model_base : s.modelPoint M B p ι e ξ ≫ B.C.A.hom =
    specMap C ≫ New.Arakelov.complexBase (complexPlace p ι ξ) :=
  transported_base ξ (s.modelParameters M B p ι e).zero
    (B.C.integralOrigin p ι).affine.universal rfl

omit [IsGalois ℚ K] in
theorem model_center : specMap constantCoeff ≫ s.modelPoint M B p ι e ξ =
    (0 : Over.mk (New.Arakelov.complexBase (complexPlace p ι ξ)) ⟶ B.C.A).left :=
  transported_center ξ (s.modelParameters M B p ι e).zero
    (B.C.integralOrigin p ι).affine.universal
    (B.C.integralOrigin p ι).affine.universal_based rfl

omit [IsGalois ℚ K] in
theorem model_double : specMap (rescale (fun _ => (2 : ℂ))) ≫ s.modelPoint M B p ι e ξ =
    s.modelPoint M B p ι e ξ ≫ (2 • 𝟙 B.C.A).left := by
  refine transported_double ξ (s.modelParameters M B p ι e).zero
    (B.C.integralOrigin p ι).affine ?_
  intro i
  have hd := (s.lawExponential M B p ι e (B.C.groupLaw p ι)).doubling_spec i
  rw [s.lawExponential_doubling] at hd
  exact hd

omit [IsGalois ℚ K] in
theorem model_lands :
    LandsIn (s.modelPoint M B p ι e ξ) (B.C.integralOrigin p ι).affine.W :=
  let Q := (B.C.integralOrigin p ι).affine
  (Q.lands Q.universal_based).comp
    (changeToComplex (ofHom (integralAt p ι)) ξ (s.modelParameters M B p ι e).zero).left

end Colmez.ChosenBottom.Stage
