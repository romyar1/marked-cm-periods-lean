import ColmezArithmetic.StageSeries
import ColmezArithmetic.GoodRepresentatives
import ColmezArithmetic.SeparationTateStage
import ColmezArithmetic.PeriodRatios

/-!
# Geometric hypotheses independent of the period functional

Specify the enlarged eigenchart and the expanded sections there before
using the period comparison. The construction of the stage, its two
maps, the geometric base change and all the local inputs are independent
of a choice of functional on the absolute Galois group.
-/
noncomputable section
open New NumberField SharedLean.CM Filter Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (σ₀ : B.L →+* ℂ) (z : ℂ) (F : IntermediateField ℚ ℂ)

structure ExtendedChart where
  model : CMModel (ω.comp M.ι) (s.field.induce S)
  [normal : IsGalois ℚ model.L]
  eigen : model.Eigenchart
  fock : model.Fock
  σ : model.L →+* ℂ
  ι : F →ₐ[ℚ] model.L
  cover : ∀ x, σ (ι x) = x
  directions : s.direction M model fock σ = s.direction M B g σ₀
  κ : (model.L →+* ℂ) → ℂ
  scalar : κ σ = z
  single : s.BottomSection M model fock σ κ

attribute [local instance] ExtendedChart.normal

def ExtendedChart.enlarged (w : s.ExtendedChart M B g σ₀ z F) (h : PeriodRatios ω P)
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U) :
    s.Enlarged M P B g U σ₀ z F :=
  ⟨w.model,w.fock,w.σ,w.ι,w.cover,w.directions,w.κ,w.scalar,
    s.primitive_of_single M w.model w.fock w.σ w.κ U (s.single_of_geometric M w.model w.fock w.σ w.κ U
      (hU s M w.model w.fock w.σ w.κ w.single)),
    h.symbols w.model w.eigen⟩

set_option maxHeartbeats 1200000 in
def ChartExtension (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∀ (F : IntermediateField ℚ ℂ), NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      (∀ i p k, (φ i).val.val p k ∈ F) →
      ∀ y : Fin r → s.Points → s.Output hx → F, (∀ i p k, (y i p k : ℂ) = C (φ i) p k) →
      ∃ w : s.ExtendedChart M B g σ₀ z F, ∀ Q : Finset s.Points, Fintype.card (↥Q) ≤ r →
        let V := evaluationMatrix (fun i p k => w.ι (y i p k)) Q
        s.RowRepresentatives M w.model l D₀ (s.tensor hx Q) V w.σ ∧
        Nonempty (s.SourceGauges hx l hc (s.levels hx l hc) M w.model (conjugateAt w.σ)
          (tensorGram w.model.L (s.tensor hx Q)) V)

set_option maxHeartbeats 1400000 in
theorem geometry_of_extension (h : PeriodRatios ω P)
    {C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx}
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U)
    (he : s.ChartExtension hx l hc M D₀ B g u σ₀ z C) :
    s.UnscaledGeometryOver hx l hc M P D₀ B g u U σ₀ z C := by
  intro r φ hs hi F hF hn hf hb hv y hy
  obtain ⟨w,hw⟩ := he r φ hs hi F hF hn hf hb hv y hy
  refine ⟨w.enlarged s M B g U σ₀ z F h hU,?_⟩
  intro Q hQ
  obtain ⟨hr,hg⟩ := hw Q hQ
  exact ⟨s.unscaledRepresentatives_of_rows M w.model l D₀ (s.tensor hx Q) _ w.σ hr,hg⟩

variable (ha : ArchSize a.Q x)

set_option maxHeartbeats 1200000 in
def ChartModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀))),
    let C := s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t
    s.BottomSection M B g σ₀ c ∧ Nonempty (s.ColumnPairing hx l hc u ha C) ∧
      s.ChartExtension hx l hc M D₀ B g u σ₀ (c σ₀) C

set_option maxHeartbeats 1300000 in
theorem series_of_chart (h : PeriodRatios ω P)
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U)
    (hm : s.ChartModel hx l hc M D₀ u ha) : s.SeriesModel hx l hc M P D₀ u U ha := by
  obtain ⟨B,g,σ₀,c,t,hs,hq,he⟩ := hm
  exact ⟨B,g,σ₀,c,t,s.single_of_geometric M B g σ₀ c U (hU s M B g σ₀ c hs),hq,
    s.geometry_of_extension hx l hc M D₀ B g u U σ₀ (c σ₀) h hU he⟩

end Stage

def ChartModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (ha : ArchSize a.Q x) (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.ChartModel hx l hc M (a.imageBudget a.charges) (s.action hx l hc) ha

set_option maxHeartbeats 1000000 in
theorem series_of_charts (h : PeriodRatios ω P)
    (hm : ChartModels (ω := ω) (j := j) (τ := τ) a) : a.SeriesModels P := by
  obtain ⟨U, hU⟩ := exists_uniform_geometric (ω := ω) (j := j) (τ := τ) a
  refine ⟨U, ?_⟩
  filter_upwards [hm] with x h₀ hx hc ha s l M
  let : WeilData s.L := s.weil.some.data
  exact s.series_of_chart hx l hc M (a.imageBudget a.charges) (s.action hx l hc)
    U ha h hU (h₀ hx hc ha s l M)

end Colmez.ChosenBottom
