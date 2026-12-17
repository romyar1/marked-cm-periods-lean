import ColmezArithmetic.SeparationIntegralDensity
import ColmezArithmetic.SeparationIntegralExponential

/-!
# Reading the integral section in the normalized Appell–Humbert frame

The only choice of a local index is made from the given open cover.
The kernel follows from the equality of the scaled period lattices.
The trace-one factor and the metric determine a nonzero reading.
-/
noncomputable section
open New New.Arakelov New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} (B : HodgeChart L n)
    (H : IntegralSection B.A) {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ)
    {I : Type} (e : InfinitePlace E ≃ I) (i : I ≃ Fin n)
    {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

def axisMap : TorusSpace E →+ (Over.mk (complexBase σ) ⟶ B.A) :=
  U.u.comp (Axis.linear e i (B.regular σ) hs).toLinearEquiv.toAddMonoidHom

structure SignedFrame (k : H.I) where
  periods : ∀ z, Axis.linear e i (B.regular σ) hs z ∈ Λ ↔ z ∈ realLattice E Unit
  F : AnalyticFrame (fun z => (axisMap B U e i hs z).left) H.bundle
  inside : LandsIn (axisMap B U e i hs 0).left (H.bundle.opens k)
  rigid : F.value 0 k = 1
  automorphy : F.Multiplier (realLattice E Unit) (fockForm _) (Chart.signedFactor E)

namespace SignedFrame
variable {B H U e i hs} {k : H.I} (R : H.SignedFrame B U e i hs k)

def chart : H.Chart σ E := by
  choose j hj using fun z => H.bundle.exists_landsIn (axisMap B U e i hs z).left
  refine ⟨axisMap B U e i hs,U.surj.comp (Axis.linear e i (B.regular σ) hs).surjective,
    fun z => (U.ker _).trans (R.periods z),j,hj,
    fun z => Units.mk0 (R.F.value z (j z)) (R.F.nonzero z (j z) (hj z))⟩

def localFrame : R.chart.Local k := ⟨R.F,fun _ => rfl,R.inside,R.rigid⟩

theorem onAxes [DecidableEq I] : R.chart.OnAxes U e i s := by
  intro j z
  change (U.u (Axis.linear e i (B.regular σ) hs (scaled e s (z • Pi.single j 1)))).left = _
  rw [Axis.linear_axis]

theorem signed : R.chart.Signed := by
  have hc : R.chart.Covers := R.chart.covers_of_linear U (Axis.linear e i (B.regular σ) hs)
    (fun _ => rfl)
  exact R.localFrame.signed_of_multiplier hc.1 R.automorphy

def coefficient : ℂ := (R.chart.exists_coeff R.signed).choose

theorem reading : R.chart.Reading R.coefficient R.chart.frameLog := ⟨R.signed,rfl,rfl⟩

theorem coefficient_ne : R.coefficient ≠ 0 := (R.chart.reading_spec R.reading).1

theorem evaluates : R.chart.read H.S = sectionFn E R.coefficient :=
  (R.chart.reading_spec R.reading).2.1

end SignedFrame
end Colmez.Vacuum.IntegralSection
