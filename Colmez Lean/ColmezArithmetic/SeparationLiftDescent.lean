import ColmezArithmetic.GoodCartierColumns
import ColmezArithmetic.SeparationLiftNormal
import ColmezArithmetic.SeparationLiftBaseChange
import ColmezArithmetic.StageLift

/-!
# Descent from geometric data over a field of definition

The normal field and the lifts of all complex evaluation coordinates
are constructed before invoking the local hypotheses. The enlargement
must preserve the original tangent directions and the scalar of the
primitive section at the distinguished embedding. It does not supply
another upper tensor or any equality of upper integrals.
-/

noncomputable section
open New NumberField SharedLean.CM Matrix Module
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (P : AbsolutePeriod) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (σ₀ : B.L →+* ℂ) (z : ℂ) (F : IntermediateField ℚ ℂ)

/-- Preservation of the marked archimedean readings under extension
to a field containing the chosen coefficients. -/
structure Enlarged where
  model : CMModel (ω.comp M.ι) (s.field.induce S)
  [normal : IsGalois ℚ model.L]
  fock : model.Fock
  σ : model.L →+* ℂ
  ι : F →ₐ[ℚ] model.L
  cover : ∀ x, σ (ι x) = x
  directions : s.direction M model fock σ = s.direction M B g σ₀
  κ : (model.L →+* ℂ) → ℂ
  scalar : κ σ = z
  primitive : s.PrimitiveSection M model fock σ κ U
  symbols : model.Symbols (periodOn P M.ι)

attribute [local instance] Enlarged.normal

variable {r : ℕ} (w : s.Enlarged M P B g U σ₀ z F)
    (y : Fin r → s.Points → s.Output hx → F)

def Enlarged.values (i : Fin r) (p : s.Points) (k : s.Output hx) := w.ι (y i p k)

set_option maxHeartbeats 800000 in
def LocalGeometry : Prop :=
  ∀ Q : Finset s.Points, Fintype.card (↥Q) ≤ r →
    let V := evaluationMatrix (w.values s hx M P B g U σ₀ z F y) Q
    s.CartierRepresentatives M w.model l D₀ (s.tensor hx Q) V w.σ ∧
    Nonempty (s.SourceGauges hx l hc (s.levels hx l hc) M w.model (conjugateAt w.σ)
      (tensorGram w.model.L (s.tensor hx Q)) V)

/-- The input on a family with a specified coefficient field is
purely geometric. Its coordinates over that field are given. -/
def GeometryOver (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∀ (F : IntermediateField ℚ ℂ), NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      (∀ i p k, (φ i).val.val p k ∈ F) →
      ∀ y : Fin r → s.Points → s.Output hx → F, (∀ i p k, (y i p k : ℂ) = C (φ i) p k) →
      ∃ w : s.Enlarged M P B g U σ₀ z F,
        s.LocalGeometry hx l hc M P D₀ B g U σ₀ z F w y

variable (A₀ : CMModel (ω.comp j) S) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀)))

include A₀ in
set_option maxHeartbeats 1400000 in
theorem descent_of_geometry (h : s.RankOne M B g σ₀ c U) (hd : DecayRange a U x)
    (hgeo : s.GeometryOver hx l hc M P D₀ B g u U σ₀ (c σ₀)
      (s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t)) :
    s.Descent hx l hc M P D₀ u U (s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t) := by
  intro r φ hs L hn hg he hφ hi
  obtain ⟨F,hF,hG,hL,hB,hy⟩ := s.integral_common_field hx l hc M B g A₀ D₀ σ₀ c U h hd t
    φ (fun i => (hs i).2) he
  let Y (i : Fin r) (p : s.Points) (k : s.Output hx) : F := ⟨_,hy i p k⟩
  obtain ⟨d,hloc⟩ := hgeo r φ hs hi F hF hG (he.trans hL) hB (fun i p k => hL (hφ i p k))
    Y (fun _ _ _ => rfl)
  let b := s.tensorPowers (c σ₀)
  let t' := s.rebaseTensor hx l hc M B g σ₀ b t d.model d.fock d.σ d.directions
  have heq := s.integral_baseChange hx l hc M B g σ₀ b t d.model d.fock d.σ d.directions
  refine ⟨d.model,d.fock,{
    σ₀ := d.σ
    c := b
    t := t'
    y := d.values s hx M P B g U σ₀ (c σ₀) F Y
    agrees := fun i => Eq.trans ?_ (heq (φ i))
    κ := d.κ
    scales := by rw [d.scalar]; rfl
    primitive := d.primitive
    finite := fun Q hQ => s.primitiveRepresentatives_of_cartier M d.model l D₀ _ _ _ (hloc Q hQ).1
    terminal := fun Q hQ => (hloc Q hQ).2
  },d.symbols,fun i => heq (φ i)⟩
  funext p k
  exact d.cover (Y i p k)

end Colmez.ChosenBottom.Stage
