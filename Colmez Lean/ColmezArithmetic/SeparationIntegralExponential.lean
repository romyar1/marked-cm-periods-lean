import ColmezArithmetic.SeparationIntegralAxes
import ColmezArithmetic.SeparationIntegralAction

/-!
# The fixed CM exponential controls the theta chart

The marking is an equality on each axis of the one specified
exponential. The inverse scaling along those axes gives the universal
property in the Weil coordinates and identifies the integral action.
-/
noncomputable section
open New New.Arakelov New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ : L →+* ℂ} (C : H.Chart σ E)
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ)

theorem covers_of_linear (f : TorusSpace E ≃L[ℂ] (Fin n → ℂ))
    (h : ∀ z, C.e z = U.u (f z)) : C.Covers := by
  have hol (z : TorusSpace E) : HolomorphicAt (fun w => (C.e w).left) z := by
    simp only [h]
    exact (U.hol (f z)).comp (f.analyticAt z)
  refine ⟨hol,⟨hol 0,fun v hv => ?_⟩,?_⟩
  · simp only [h] at hv
    have ht : IsFirstOrderConst (fun w => (U.u w).left) (f 0) (f v) :=
      (isJet_comp_iff f.hasFDerivAt (U.hol _)).mp hv
    rw [map_zero] at ht
    exact f.injective ((U.immersion.2 _ ht).trans (map_zero f).symm)
  · intro W _ γ hγ
    obtain ⟨g,hg⟩ := U.universal γ hγ
    refine ⟨f.symm.toContinuousLinearMap.comp g,fun w => ?_⟩
    change C.e (f.symm (g w)) = _
    rw [h,ContinuousLinearEquiv.apply_symm_apply,hg]

variable {I : Type} [Fintype I] [DecidableEq I] (e : InfinitePlace E ≃ I)
    (i : I ≃ Fin n) (s : I → ℂ)

def OnAxes : Prop :=
  ∀ (j : I) (z : ℂ), (C.e (scaled e s (z • Pi.single j 1))).left =
    (U.u (z • (Matrix.diagonal (B.t σ)).mulVec (Pi.single (i j) 1))).left

theorem linear_of_axes (hs : ∀ j, s j ≠ 0) (h : C.OnAxes U e i s) (z : TorusSpace E) :
    C.e z = U.u (Axis.linear e i (B.regular σ) hs z) :=
  Axis.lift e i (B.regular σ) hs C.e U.u (fun j a => Over.OverMorphism.ext (h j a)) z

theorem covers_of_axes (hs : ∀ j, s j ≠ 0) (h : C.OnAxes U e i s) : C.Covers :=
  C.covers_of_linear U _ (C.linear_of_axes U e i s hs h)

theorem equivariant_of_axes (hs : ∀ j, s j ≠ 0) (h : C.OnAxes U e i s)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a) :
    C.Equivariant := by
  intro a z
  rw [C.linear_of_axes U e i s hs h,C.linear_of_axes U e i s hs h,
    Axis.linear_action e i (B.regular σ) hs d σ ha,U.action]

end Colmez.Vacuum.IntegralSection.Chart
