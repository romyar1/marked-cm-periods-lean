import ColmezArithmetic.RankFillingCoordinates
import ColmezArithmetic.RankFillingClasses

/-!
# The exact ratio of the marked second moments

The cancellation of the reduced H factor follows the computation
of Axiom Math, `New/Spanning/Unfolding/FillingAdmissible.lean`,
lines 1333–1351, revision c578e9b1, under Apache 2.0. See
`third_party/erh-totally-real`. Here the number of classes,
the dimension and the two ranks are evaluated on the marked stage.
-/
noncomputable section
open New New.Filling NumberField SharedLean.CM
open scoped Classical

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem ratio_formula (hd : 0 < S.sourceDim)
    (hc : (Fintype.card S.Classes : ℝ) = Nat.card (S.reducedImage besselH) *
      (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E * mass E 𝔰.k) :
    S.mainSecondMoment / S.identitySecondMoment =
      Fintype.card S.BesselCoord * (S.N ^ 𝔰.k - 1) ^ Core.numInfPlaces E * mass E 𝔰.k /
      (S.besselDegree * mass E 𝔰.r * S.unipotentOrder) := by
  have hH : (Nat.card (S.reducedImage besselH) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hd' : (S.sourceDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    _ = S.sourceDim / (Nat.card (S.reducedImage besselS) * (S.besselDegree * mass E 𝔰.r)) := by
      rw [mainSecondMoment, identitySecondMoment]
      field_simp
    _ = _ := by
      rw [sourceDim, card_reducedImage_besselS, Nat.cast_mul, Nat.cast_mul, hc]
      field_simp

end Colmez.RankFilling

namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)
    (hB : s.RealType hx l Y F B)

local notation "D₀" => s.fillingData hx l hc h B

include hB in
theorem fillingData_ratio :
    (D₀).mainSecondMoment / (D₀).identitySecondMoment =
      Fintype.card (s.Input hx 0) * ((l.N : ℝ) ^ k x - 1) ^ s.f * mass s.L (k x) /
        ((D₀).besselDegree * mass s.L (R x) * ((l.p₀ * l.p₁ : ℕ) : ℝ) ^
          (s.f * ((s.initialShape hx).ϱ * (2 * k x + 2 * (s.initialShape hx).ϱ + 1)))) := by
  rw [ratio_formula D₀ (s.fillingData_positive hx l hc h Y F B hB)
    (s.fillingData_classes hx l hc h B), s.fillingData_coord hx l hc h Y F B hB,
    unipotentOrder, s.shape_k hx, s.shape_r hx, Nat.cast_pow]
  rfl

end Colmez.ChosenBottom.Stage
