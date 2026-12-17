import ColmezArithmetic.GoodThetaData
import ColmezArithmetic.GoodThetaScalar
import ColmezArithmetic.GoodSmoothRefinement
import ColmezArithmetic.GoodSmoothInversion

/-!
# The Poincaré graph comparison for the canonical trace-one scalar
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

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (U : MvPowerSeries I ℂ_[p.val])

/-- Rigidification, the cube and Rosati comparisons, and the
identification of the symmetric theta line with the restriction of
the Poincaré line to the graph of the trace-one scalar. -/
structure PoincareFrame : Prop where
  normalized : U.constantCoeff = 1
  cube : ∃ V, (s.modelParameters M B p ι e).Comparison V ∧ Local.Ordinary.Cube U V
  rosati : ∀ z : 𝓞 s.L, ∃ V, (s.modelParameters M B p ι e).Comparison V ∧
    Adjunction U V (fun i => s.valueAt M B p ι (e i) z)
      (fun i => s.dualValueAt M B p ι (e i) z)
  graph :
    let q := s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)
    SmoothRatio (s.modelParameters M B p ι e) (U ^ 2 * rescale q U) (rescale (1+q) U)

variable {U}

omit [IsGalois ℚ K] in
theorem poincare_refinement (h : s.PoincareFrame M B p ι e U) :
    SmoothRatio (s.modelParameters M B p ι e) U
      (biform U 1 (s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data))) := by
  let q := s.bottomAction M B p ι e (@BottomData.thetaScalar E a.F _ a.t _ _ a.data)
  apply SmoothRatio.cancel (H := rescale 1 U * rescale q U) _ (by simp [h.normalized])
  rw [biform_mul _ _ h.normalized,rescale_one,RingHom.id_apply,← mul_assoc,← sq]
  exact h.graph

omit [IsGalois ℚ K] in
/-- This argument does not divide by two. -/
theorem poincare_similitudes (hB : B.Eigenchart) (h : s.PoincareFrame M B p ι e U) :
    s.SmoothSimilitudes M B p ι e (s.modelParameters M B p ι e) U := by
  let P := s.modelParameters M B p ι e
  have ho := s.modelIntegerActions M B p ι e hB
  have ha : SmoothAddition P := (s.lawExponential M B p ι e (B.C.groupLaw p ι)).smooth
  have hs (v : 𝓞 a.F) : SmoothAction P (s.bottomAction M B p ι e v) :=
    (s.bottom_action_values M B p ι e v).1 ▸ ho.action (s.bottomScalar v)
  intro v n hv _
  have hc : ∃ V, P.Comparison V ∧ Adjunction U V (s.bottomAction M B p ι e v)
      (s.bottomAction M B p ι e (star v)) := by
    obtain ⟨he,he'⟩ := s.bottom_action_values M B p ι e v
    rw [← he,← he']
    exact h.rosati (s.bottomScalar v)
  exact smooth_refined_similitude h.normalized h.cube ha
    (s.bottom_action_bounded M B p ι e _) (hs _) (s.poincare_refinement M B p ι e h)
    (s.bottom_action_bounded M B p ι e v) (hs v) hc (s.bottom_action_norm M B p ι e hv)

omit [IsGalois ℚ K] in
theorem smoothFrame_of_poincare (hB : B.Eigenchart) (h : s.PoincareFrame M B p ι e U) :
    s.SmoothFrame M B p ι e (s.modelParameters M B p ι e) U := by
  refine ⟨h.normalized,h.cube,inversion_of_smooth_ratio ?_,h.rosati⟩
  have hn : s.bottomAction M B p ι e (-1) = -1 := by
    funext i
    change ((s.bottomEmbedding M B p ι (s.bottomBlock (e i))) (-1) : ℂ_[p.val]) = -1
    rw [map_neg,map_one,UniformSpace.Completion.coe_neg,UniformSpace.Completion.coe_one]
  have hh : SmoothRatio (s.modelParameters M B p ι e)
      (rescale (s.bottomAction M B p ι e (-1)) U) (U ^ 1) :=
    s.poincare_similitudes M B p ι e hB h (-1) 1 (by simp) one_ne_zero
  rwa [hn,pow_one] at hh

end Colmez.ChosenBottom.Stage
