import ColmezArithmetic.StageInteger

/-!
# Keeping the eigenchart in geometric descent

The selected field gives a model with diagonal CM action. Retain
the eigenchart itself through the construction of the determinant
columns, without assigning a period value to any function.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Module Filter
open scoped Classical Matrix
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (σ₀ : B.L →+* ℂ) (A₀ : CMModel (ω.comp j) S) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀)))

attribute [local instance] FramedChart.normal

include A₀ in
set_option maxHeartbeats 1900000 in
theorem descend_eigen (hAB : M.Transfers B A₀) (h : s.RankOne M B g σ₀ c U) (hd : DecayRange a U x)
    (hU : UniformGeometric (ω := ω) (j := j) (τ := τ) a U)
    (hgeo : s.IntegerExtension hx l hc M D₀ B g u σ₀ (c σ₀)
      (s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t))
    (r : ℕ) (φ : Fin r → s.Source hx l hc)
    (hs : ∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val)
    (hi : LinearIndependent ℂ (fun i => s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t (φ i))) :
    ∃ (N : CMModel (ω.comp M.ι) (s.field.induce S)) (f : N.Fock)
      (w : s.Realization hx l hc M N f D₀ U φ), M.Transfers N A₀ ∧
      LinearIndependent ℂ (fun i => s.integral hx l hc M N f w.σ₀ w.c w.t (φ i)) := by
  obtain ⟨L,hn,hg,he,hφ⟩ := Short.common_field (K := (s.levels hx l hc).L 0)
    (κ := (s.diagram hx).input) (e := (s.diagram hx).sourceTwist 0)
    (B := s.rawShort) φ (fun i => (hs i).2)
  obtain ⟨F,hF,hG,hL,hB,hy⟩ := s.integral_common_field hx l hc M B g A₀ D₀ σ₀ c U h hd t
    φ (fun i => (hs i).2) he
  let Y (i : Fin r) (p : s.Points) (k : s.Output hx) : F := ⟨_,hy i p k⟩
  obtain ⟨d,hloc⟩ := hgeo r φ hs hi F hF hG (he.trans hL) hB (fun i p k => hL (hφ i p k))
    Y (fun _ _ _ => rfl)
  have hp := s.primitive_of_single M d.model d.fock d.σ d.κ U
    (s.single_of_geometric M d.model d.fock d.σ d.κ U
      (hU s M d.model d.fock d.σ d.κ (s.bottom_of_level_one M d.model d.fock d.σ d.κ d.single)))
  let b := s.tensorPowers (c σ₀)
  let t' := s.rebaseTensor hx l hc M B g σ₀ b t d.model d.fock d.σ d.directions
  have heq := s.integral_baseChange hx l hc M B g σ₀ b t d.model d.fock d.σ d.directions
  refine ⟨d.model,d.fock,{
    σ₀ := d.σ
    c := b
    t := t'
    y := fun i p k => d.ι (Y i p k)
    agrees := fun i => Eq.trans ?_ (heq (φ i))
    κ := d.κ
    scales := by rw [d.scalar]; rfl
    primitive := hp
    finite := fun Q hQ => ?_
    terminal := fun Q hQ => (hloc Q hQ).2
  },d.transfer A₀ hAB,?_⟩
  · funext p k
    exact d.cover (Y i p k)
  · have ht := s.tangentRepresentatives_of_scheme M d.model l D₀ (s.tensor hx Q) _ d.σ (hloc Q hQ).1
    have hj := s.jacobianRepresentatives_of_tangent M d.model l D₀ (s.tensor hx Q) _ d.σ ht
    have hl := s.latticeRepresentatives_of_jacobian M d.model l D₀ (s.tensor hx Q) _ d.σ hj
    exact s.primitiveRepresentatives_of_cartier M d.model l D₀ _ _ _
      (s.cartierRepresentatives_of_integers M d.model l D₀ (s.tensor hx Q) _ d.σ
        (s.integerRepresentatives_of_lattice M d.model l D₀ (s.tensor hx Q) _ d.σ hl))
  · rw [funext (fun i => heq (φ i))] at hi
    exact hi

end Stage
end Colmez.ChosenBottom
