import ColmezArithmetic.SeparationSignRecover
import ColmezArithmetic.SeparationPhaseAxes

/-!
# Unnormalized analytic frames in fixed coordinates

The chart is indexed by the original set of infinite places, even when
the CM type changes. The metric refers to the kernel of the underlying
exponential. It has no finite adelic parameter.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
namespace AnalyticFrame
variable {V W : Type} [FinComplexSpace V] [FinComplexSpace W] {X : Scheme.{0}} {I : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I} (F : AnalyticFrame p L)
    {q : W → (Spec (of ℂ) ⟶ X)} (m : W →L[ℂ] V) (he : ∀ z, q z = p (m z))

def along : AnalyticFrame q L where
  value z j := F.value (m z) j
  nonzero z j hj := F.nonzero _ j (by rwa [he] at hj)
  analytic z j hj := (F.analytic (m z) j (by rwa [he] at hj)).comp (m.analyticAt z)
  transition z i j hi hj := by
    rw [he] at hi hj ⊢
    exact F.transition _ _ _ hi hj

def normalize (k : I) (h : LandsIn (p 0) (L.opens k)) : AnalyticFrame p L where
  value z i := F.value z i / F.value 0 k
  nonzero z i hi := div_ne_zero (F.nonzero _ _ hi) (F.nonzero _ _ h)
  analytic z i hi := (F.analytic _ _ hi).div analyticAt_const (F.nonzero _ _ h)
  transition z i j hi hj := by
    rw [div_mul_eq_mul_div,F.transition _ _ _ hi hj]

theorem normalize_metric {Λ : Submodule ℤ V} {B : RealComplexForm V}
    (k : I) (h : LandsIn (p 0) (L.opens k)) (hm : F.Metric Λ B) :
    (F.normalize k h).Metric Λ B := by
  intro l hl z i hi
  change ‖F.value (z+l) i / F.value 0 k‖ = _ * ‖F.value z i / F.value 0 k‖
  rw [norm_div,norm_div,hm _ hl _ _ hi,mul_div_assoc]

end AnalyticFrame

namespace IntegralSection
open Refinement
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ)
    {I : Type} [Fintype I] (e : InfinitePlace E ≃ I) (i : I ≃ Fin n)
    {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

def metricChart (H : IntegralSection B.A)
    (hp : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit)
    (F : AnalyticFrame (fun z => (axisMap B U e i hs z).left) H.bundle) : H.Chart σ E := by
  choose j hj using fun z => H.bundle.exists_landsIn (axisMap B U e i hs z).left
  exact ⟨axisMap B U e i hs,U.surj.comp (Axis.linear e i (B.regular σ) hs).surjective,
    fun z => (U.ker _).trans (hp z),j,hj,fun z => Units.mk0 _ (F.nonzero z _ (hj z))⟩

set_option maxHeartbeats 1600000 in
def signedFrameOfMetric (H : IntegralSection B.A) (k : H.I)
    (hp : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e v)) a) = Φ v a)
    (hg : (ratio H.bundle (characteristic E)).picClass = 0)
    (hi : LandsIn (0 : Over.mk (complexBase σ) ⟶ B.A).left (H.bundle.opens k))
    (F : AnalyticFrame (fun z => (axisMap B U e i hs z).left) H.bundle)
    (hm : F.Metric (realLattice E Unit) (fockForm _)) :
    H.SignedFrame B U e i hs k := by
  let C := metricChart U e i hs H hp F
  have h₀ : LandsIn (axisMap B U e i hs 0).left (H.bundle.opens k) := by rwa [map_zero]
  have hc := C.covers_of_linear U (Axis.linear e i (B.regular σ) hs) (fun _ => rfl)
  have act : C.Equivariant := by
    intro a z
    change U.u (Axis.linear e i (B.regular σ) hs (diagonal a z)) =
      a • U.u (Axis.linear e i (B.regular σ) hs z)
    rw [Axis.linear_action e i (B.regular σ) hs d σ ha,U.action]
  exact ⟨hp,F.normalize k h₀,h₀,div_self (F.nonzero 0 _ h₀),
    C.signed_of_metric (F.normalize k h₀) (characteristic E) hc act
      (F.normalize_metric k h₀ hm) (characteristic_trace E) rfl hg⟩

omit [WeilData E] [ModuleObj (𝓞 E) B.A] in
theorem conjugate_inside {k : H.I}
    (hi : LandsIn (0 : Over.mk (complexBase σ) ⟶ B.A).left (H.bundle.opens k))
    (ρ : ℂ ≃+* ℂ) :
    LandsIn (0 : Over.mk (complexBase ((ρ : ℂ →+* ℂ).comp σ)) ⟶ B.A).left (H.bundle.opens k) := by
  let f : Over.mk (complexBase ((ρ : ℂ →+* ℂ).comp σ)) ⟶ Over.mk (complexBase σ) :=
    Over.homMk (specMap (ρ : ℂ →+* ℂ)) (by
      change specMap (ρ : ℂ →+* ℂ) ≫ complexBase σ = complexBase _
      rw [specMap,complexBase,complexBase,← Spec.map_comp]
      rfl)
  have hx := hi.comp f.left
  rw [← Over.comp_left,comp_zero] at hx
  exact hx

end IntegralSection
end Colmez.Vacuum
