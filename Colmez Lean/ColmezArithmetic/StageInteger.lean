import ColmezArithmetic.ComponentInduction
import ColmezArithmetic.StageCharts
import ColmezArithmetic.RankRowStandard
import ColmezArithmetic.SeparationModelStage
import ColmezArithmetic.GoodSchemeData

/-!
# From polarized sections and integral endomorphisms to the stage geometry

The level-one pullback supplies the polarized tower identities.
The comparison of cotangent lattices supplies the Cartier representatives.
The real type and the admissibility of its filling are constructed here.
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

structure FramedChart where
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
  single : s.LevelOneSection M model fock σ κ
  transfer : ∀ A₀ : CMModel (ω.comp j) S, M.Transfers B A₀ → M.Transfers model A₀

attribute [local instance] FramedChart.normal

def FramedChart.enlarged (w : s.FramedChart M B g σ₀ z F) (h : PeriodRatios ω P)
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U) :
    s.Enlarged M P B g U σ₀ z F :=
  ⟨w.model,w.fock,w.σ,w.ι,w.cover,w.directions,w.κ,w.scalar,
    s.primitive_of_single M w.model w.fock w.σ w.κ U (s.single_of_geometric M w.model w.fock w.σ w.κ U
      (hU s M w.model w.fock w.σ w.κ (s.bottom_of_level_one M w.model w.fock w.σ w.κ w.single))),
    h.symbols w.model w.eigen⟩

set_option maxHeartbeats 1200000 in
def IntegerExtension (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∀ (F : IntermediateField ℚ ℂ), NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      (∀ i p k, (φ i).val.val p k ∈ F) →
      ∀ y : Fin r → s.Points → s.Output hx → F, (∀ i p k, (y i p k : ℂ) = C (φ i) p k) →
      ∃ w : s.FramedChart M B g σ₀ z F, ∀ Q : Finset s.Points, Fintype.card (↥Q) ≤ r →
        let V := evaluationMatrix (fun i p k => w.ι (y i p k)) Q
        s.SchemeRepresentatives M w.model l D₀ (s.tensor hx Q) V w.σ ∧
        Nonempty (s.SourceGauges hx l hc (s.levels hx l hc) M w.model (conjugateAt w.σ)
          (tensorGram w.model.L (s.tensor hx Q)) V)

set_option maxHeartbeats 1400000 in
theorem geometry_of_integer (h : PeriodRatios ω P)
    {C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx}
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U)
    (he : s.IntegerExtension hx l hc M D₀ B g u σ₀ z C) :
    s.GeometryOver hx l hc M P D₀ B g u U σ₀ z C := by
  intro r φ hs hi F hF hn hf hb hv y hy
  obtain ⟨w,hw⟩ := he r φ hs hi F hF hn hf hb hv y hy
  refine ⟨w.enlarged s M B g U σ₀ z F h hU,?_⟩
  intro Q hQ
  obtain ⟨hr,hg⟩ := hw Q hQ
  have ht := s.tangentRepresentatives_of_scheme M w.model l D₀ (s.tensor hx Q) _ w.σ hr
  have hj := s.jacobianRepresentatives_of_tangent M w.model l D₀ (s.tensor hx Q) _ w.σ ht
  have hl := s.latticeRepresentatives_of_jacobian M w.model l D₀ (s.tensor hx Q) _ w.σ hj
  exact ⟨s.cartierRepresentatives_of_integers M w.model l D₀ (s.tensor hx Q) _ w.σ
    (s.integerRepresentatives_of_lattice M w.model l D₀ (s.tensor hx Q) _ w.σ hl),hg⟩

variable (ha : ArchSize a.Q x) (hf : a.FillingRoom x)

set_option maxHeartbeats 1200000 in
def IntegerModel : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀))),
    let C := s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t
    s.LevelOneSection M B g σ₀ c ∧ s.RowInput hx l hc hf u ha C ∧
      s.IntegerExtension hx l hc M D₀ B g u σ₀ (c σ₀) C

set_option maxHeartbeats 1900000 in
theorem geometry_of_integerModel (h : PeriodRatios ω P)
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U)
    (hr : a.SkewRoom x) (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hi : W.α⁻¹.val ∈ Ô s.L)
    (hm : s.IntegerModel hx l hc M D₀ u ha hf) : s.Geometry hx l hc M P D₀ u U ha := by
  obtain ⟨B,g,σ₀,c,t,hs,hq,he⟩ := hm
  have hb := s.bottom_of_level_one M B g σ₀ c hs
  have hv := s.algebraic_of_single M B g σ₀ c U
    (s.single_of_geometric M B g σ₀ c U (hU s M B g σ₀ c hb))
  exact ⟨B,g,σ₀,c,t,s.division_of_algebraic M B g σ₀ c U hv,
    s.kernel_of_initial hx l hc hf u ha _ hr hj hi
      (s.initial_of_standard hx l hc hf u ha _ hr hj hi (s.standard_of_row hx l hc hf u ha _ hq)),
    s.geometry_of_integer hx l hc M D₀ B g u U σ₀ (c σ₀) h hU he⟩

end Stage

def IntegerModels (a : ChosenBottom S ((ω.comp j).comp τ)) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (ha : ArchSize a.Q x) (hf : a.FillingRoom x) (s : a.Stage x) (l : s.Levels)
    (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.IntegerModel hx l hc M (a.imageBudget a.charges) (s.action hx l hc) ha hf

set_option maxHeartbeats 1300000 in
theorem geometries_of_integers (h : PeriodRatios ω P)
    (hm : IntegerModels (ω := ω) (j := j) (τ := τ) a) : a.Geometries P := by
  obtain ⟨U, hU⟩ := exists_uniform_geometric (ω := ω) (j := j) (τ := τ) a
  refine ⟨U, ?_⟩
  filter_upwards [hm,a.fillingRoom,a.skewRoom] with x h₀ hf hr hx hc ha s l M
  let : WeilData s.L := s.weil.some.data
  exact s.geometry_of_integerModel hx l hc M (a.imageBudget a.charges) (s.action hx l hc)
    U ha hf h hU hr s.weil.some.j_eq s.weil.some.integral (h₀ hx hc ha hf s l M)

end Colmez.ChosenBottom
