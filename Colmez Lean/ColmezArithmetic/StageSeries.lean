import ColmezArithmetic.StageFilling
import ColmezArithmetic.GoodUnscaledGeometry
import ColmezArithmetic.SeparationVacuumSingleStage
import ColmezArithmetic.StageGeometry

/-!
# Geometric stages from the original theta sections

The integral section is tested under one similitude. At finite
primes the original expansions are given before the changes of
radius. On the analytic side the input compares a single basis
column at a time and uses the unscaled Riesz period.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (P : AbsolutePeriod) (D₀ : Budget a)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (ha : ArchSize a.Q x)

set_option maxHeartbeats 1200000 in
def SeriesModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀))),
    let C := s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t
    s.SingleSection M B g σ₀ c U ∧ Nonempty (s.ColumnPairing hx l hc u ha C) ∧
      s.UnscaledGeometryOver hx l hc M P D₀ B g u U σ₀ (c σ₀) C

set_option maxHeartbeats 1500000 in
theorem geometry_of_series (h : s.SeriesModel hx l hc M P D₀ u U ha) :
    s.Geometry hx l hc M P D₀ u U ha := by
  obtain ⟨B,g,σ₀,c,t,hc₀,⟨q⟩,hgeo⟩ := h
  have hv := s.algebraic_of_single M B g σ₀ c U hc₀
  exact ⟨B,g,σ₀,c,t,s.division_of_algebraic M B g σ₀ c U hv,
    ⟨s.kernelPairing_of_columns hx l hc u ha _ q⟩,
    s.geometryOver_of_unscaled hx l hc M P D₀ B g u U σ₀ (c σ₀) hgeo⟩

end Stage

def SeriesModels (a : ChosenBottom S ((ω.comp j).comp τ)) (P : AbsolutePeriod) : Prop :=
  ∃ U : Finset a.F, ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (ha : ArchSize a.Q x) (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.SeriesModel hx l hc M P (a.imageBudget a.charges) (s.action hx l hc) U ha

set_option maxHeartbeats 1000000 in
theorem geometries_of_series (h : a.SeriesModels P) : a.Geometries P := by
  obtain ⟨U, h⟩ := h
  refine ⟨U, ?_⟩
  filter_upwards [h] with x h₀ hx hc ha s l M
  let : WeilData s.L := s.weil.some.data
  exact s.geometry_of_series hx l hc M P (a.imageBudget a.charges) (s.action hx l hc)
    U ha (h₀ hx hc ha s l M)

end Colmez.ChosenBottom
