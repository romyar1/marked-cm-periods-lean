import ColmezArithmetic.StageBaseLine
import ColmezArithmetic.SeparationIntegralFrame
import ColmezArithmetic.SeparationSeedPull

/-!
# Signed sections over an enlarged coefficient field

The pullback of the analytic frame keeps its normalized value at the
origin. The transition law allows different choices of a local chart
when reading the two sections.
-/
noncomputable section
open New New.Space New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem section_injective : Function.Injective (sectionFn E) := by
  intro a b h
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (stdSpace E Unit).entireTheta_vacElem_ne_zero
  rw [sectionFn,sectionFn,← entireThetaHom_apply,← entireThetaHom_apply,
    map_smul,map_smul,entireThetaHom_apply] at h
  exact mul_right_cancel₀ hz (congrFun h z)

variable {K T : Type} [Field K] [NumberField K] [Field T] [NumberField T] [Algebra K T]
    {n : ℕ} {C : HodgeChart K n} {H : IntegralSection C.A}
    {σ : T →+* ℂ} [ModuleObj (𝓞 E) C.A] [ModuleObj (𝓞 E) (C.extend T).A]
    {d : Fin n → E →ₐ[ℚ] K} {d' : Fin n → E →ₐ[ℚ] T}
    {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {U : CMExponential C.A d (σ.comp (algebraMap K T)) Λ}
    (U' : CMExponential (C.extend T).A d' σ Λ')
    {I : Type} {e : InfinitePlace E ≃ I} {i : I ≃ Fin n}
    {s : I → ℂ} {hs : ∀ j, s j ≠ 0} {k : H.I}
    (R : H.SignedFrame C U e i hs k)
    (b' : Module.Basis Unit (𝓞 T) ((C.extendLine T H.bundle).H0 (𝓞 T)))
    (hΛ : Λ' = Λ)
    (hU : ∀ v, (U'.u v).left ≫ (C.projection T).left = (U.u v).left)

local notation "H₁" => ofBasis (C.extendLine T H.bundle) b'

include hU in
omit [WeilData E] in
theorem axis_projection (z : TorusSpace E) :
    (axisMap (C.extend T) U' e i hs z).left ≫ (C.projection T).left =
      (axisMap C U e i hs z).left :=
  hU (Axis.linear e i (C.regular _) hs z)

include hU in
omit [WeilData E] in
theorem axis_inside {I₀ : Type} (L : LineBundle C.A.left I₀) (z : TorusSpace E) (j : I₀) :
    LandsIn (axisMap (C.extend T) U' e i hs z).left ((C.extendLine T L).opens j) ↔
      LandsIn (axisMap C U e i hs z).left (L.opens j) := by
  rw [← axis_projection U' hU]
  exact landsIn_preimage

set_option maxHeartbeats 1100000 in
def SignedFrame.extend : (H₁).SignedFrame (C.extend T) U' e i hs k where
  periods z := by
    rw [hΛ]
    exact R.periods z
  F := R.F.pull (C.projection T).left (ContinuousLinearMap.id ℂ _) (axis_projection U' hU)
  inside := (axis_inside (U := U) (e := e) (i := i) (hs := hs) U' hU H.bundle 0 k).mpr R.inside
  rigid := R.rigid
  automorphy := fun l hl z j hj => R.automorphy l hl z j
    ((axis_inside (U := U) (e := e) (i := i) (hs := hs) U' hU H.bundle z j).mp hj)

set_option maxHeartbeats 1400000 in
theorem SignedFrame.extend_coefficient (hb : b' () = C.extendSection T H.bundle H.S) :
    (R.extend U' b' hΛ hU).coefficient = R.coefficient := by
  let R' := R.extend U' b' hΛ hU
  apply section_injective (E := E)
  rw [← R'.evaluates,← R.evaluates]
  funext z
  let j := R'.chart.index z
  have he : (R'.chart.e z).left ≫ (C.projection T).left = (R.chart.e z).left :=
    axis_projection U' hU z
  have hj : LandsIn (R.chart.e z).left (H.bundle.opens j) := by
    rw [← he]
    exact landsIn_preimage.mp (R'.chart.inside z)
  rw [← R.localFrame.reading z j hj]
  change R.F.value z j * (b' ()).val j (of ℂ) (R'.chart.e z).left =
    R.F.value z j * H.S.val j (of ℂ) (R.chart.e z).left
  rw [hb,← he]
  rfl

end Colmez.Vacuum.IntegralSection
