import ColmezArithmetic.SeparationSignFrame

/-!
# The same Gaussian metric in all CM types above one embedding

A single analytic frame in fixed coordinates works for any relabeling
of the periods. The integral graph comparison can be checked at the
original CM type.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
open Refinement
variable {E F : Type} [Field E] [CMType E] [Field F] [CMType F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 F) B.A] {d : Fin n → F →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ)
    (e : InfinitePlace F ≃ InfinitePlace E) (i : InfinitePlace E ≃ Fin n)
    {s : InfinitePlace E → ℂ} (hs : ∀ j, s j ≠ 0)

abbrev fixedAxes := U.u.comp (Axis.linear (Equiv.refl (InfinitePlace E)) i
  (B.regular σ) hs).toLinearEquiv.toAddMonoidHom

structure Gaussian (H : IntegralSection B.A) where
  frame : AnalyticFrame (fun z => (fixedAxes U i hs z).left) H.bundle
  metric : ∀ l, Axis.linear (Equiv.refl (InfinitePlace E)) i (B.regular σ) hs l ∈ Λ →
    ∀ z j, LandsIn (fixedAxes U i hs z).left (H.bundle.opens j) →
      ‖frame.value (z+l) j‖ = ‖Complex.exp (fockForm _ l z + fockForm _ l l / 2)‖ * ‖frame.value z j‖

variable [WeilData F]

set_option maxHeartbeats 1400000 in
def signedOfGaussian (H : IntegralSection B.A) (k : H.I)
    (hp : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice F Unit)
    (ha : ∀ v : InfinitePlace F, ∀ a : 𝓞 F, σ (d (i (e v)) a) = Φ v a)
    (hg : (ratio H.bundle (characteristic F)).picClass = 0)
    (hi : LandsIn (0 : Over.mk (complexBase σ) ⟶ B.A).left (H.bundle.opens k))
    (G : Gaussian U i hs H) :
    H.SignedFrame B U e i hs k := by
  let f := Equiv.refl (InfinitePlace E)
  let r := permute e f
  have he (z : TorusSpace F) : Axis.linear f i (B.regular σ) hs (r z) =
      Axis.linear e i (B.regular σ) hs z :=
    permute_axes e f i _ _ hs hs rfl rfl z
  have hx (z : TorusSpace F) : (axisMap B U e i hs z).left = (fixedAxes U i hs (r z)).left := by
    change (U.u (Axis.linear e i (B.regular σ) hs z)).left =
      (U.u (Axis.linear f i (B.regular σ) hs (r z))).left
    rw [he]
  refine signedFrameOfMetric U e i hs H k hp ha hg hi
    (G.frame.along r.toContinuousLinearMap hx) ?_
  intro l hl z j hj
  change ‖G.frame.value (r (z+l)) j‖ = _ * ‖G.frame.value (r z) j‖
  have hm : Axis.linear f i (B.regular σ) hs (r l) ∈ Λ := by rw [he]; exact (hp l).mpr hl
  rw [map_add,G.metric _ hm _ _ (by rwa [← hx]),permute_form e f,permute_form e f]

end Colmez.Vacuum.IntegralSection
