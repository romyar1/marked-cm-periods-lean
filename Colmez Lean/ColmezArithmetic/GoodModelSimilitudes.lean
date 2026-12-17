import ColmezArithmetic.GoodBottomValues
import ColmezArithmetic.GoodSmoothSimilitude

/-!
# The smooth similitude identity for the CM model away from 2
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

open Local.Good Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    {U : MvPowerSeries I ℂ_[p.val]}

omit [IsGalois ℚ K] in
theorem modelIntegerActions (hB : B.Eigenchart) :
    s.IntegerActions M B p ι e (s.modelParameters M B p ι e) :=
  s.integerActions_of_basis M B p ι e _
    (s.lawExponential M B p ι e (B.C.groupLaw p ι)).smooth
    (s.modelBasisActions M B p ι e hB)

omit [IsGalois ℚ K] in
theorem modelSimilitudes (hB : B.Eigenchart) (hp : p.val ≠ 2)
    (h : s.SmoothFrame M B p ι e (s.modelParameters M B p ι e) U) :
    s.SmoothSimilitudes M B p ι e (s.modelParameters M B p ι e) U := by
  let P := s.modelParameters M B p ι e
  have ho := s.modelIntegerActions M B p ι e hB
  obtain ⟨J,hj,hj'⟩ := ho.tangent
  have hh : SmoothSymmetric P U := ⟨h.normalized,h.cube,h.inverse⟩
  have ha : SmoothAddition P := (s.lawExponential M B p ι e (B.C.groupLaw p ι)).smooth
  intro v n hv _
  obtain ⟨he,he'⟩ := s.bottom_action_values M B p ι e v
  have hs : SmoothAction P (s.bottomAction M B p ι e v) := he ▸ ho.action (s.bottomScalar v)
  have hc : ∃ V, P.Comparison V ∧ Adjunction U V (s.bottomAction M B p ι e v)
      (s.bottomAction M B p ι e (star v)) := by
    rw [← he,← he']
    exact h.rosati (s.bottomScalar v)
  exact hh.similitude ha hj hj' hp (s.bottom_action_bounded M B p ι e v) hs hc
    (s.bottom_action_norm M B p ι e hv)

end Colmez.ChosenBottom.Stage
