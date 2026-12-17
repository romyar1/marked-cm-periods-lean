import ColmezArithmetic.StageInteger
import ColmezArithmetic.StageAdelicLists
import ColmezArithmetic.StageIntegralLocal
import ColmezArithmetic.GoodReadingData

/-!
# The two finite calculations from integral arguments

The data of the enlarged model refer only to the value at a single
integral argument. There is no choice of a row isometry, of clearing
matrices, or of a common field of definition of p-adic source forms
in this hypothesis.
-/
noncomputable section
open New New.Space New.Gf NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [WeilData s.L] (σ : B.L →+* ℂ) (z : ℂ)

set_option maxHeartbeats 850000 in
def ReadExtension (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc (s.action hx l hc) ∧ Short.IsShort s.rawShort (φ i).val) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∀ (F : IntermediateField ℚ ℂ), NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      (∀ i p k, (φ i).val.val p k ∈ F) →
      ∀ y : Fin r → s.Points → s.Output hx → F, (∀ i p k, (y i p k : ℂ) = C (φ i) p k) →
      ∃ w : s.FramedChart M B g σ z F, ∀ p : Nat.Primes, p ≠ s.terminal l →
        ∀ ρ : w.model.L →+* PadicAlgCl p.val, ∀ u ∈ integralAbove (EndRows x) p.val, ∀ i k,
          s.ReadingLocalExpansion M w.model p ρ l D₀ (ρ (w.ι (y i u k)))

variable [Fact l.N.Prime] (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {Z : Type} [Fintype Z] (w : Z → ℂ) (d : Z → ∀ r, (s.arrowSpace r).finitePart)

set_option maxHeartbeats 1550000 in
theorem integer_of_read (ha : ArchSize a.Q x)
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w d)
    (hw : s.DirectIntegral hx l hc M B g σ w d)
    (hr : s.ReadExtension hx l hc M D₀ B g σ z (s.integral hx l hc M B g σ c T₀)) :
    s.IntegerExtension hx l hc M D₀ B g (s.action hx l hc) σ z (s.integral hx l hc M B g σ c T₀) := by
  intro r φ hs hi F hF hn hf hb hv y hy
  obtain ⟨v,hv⟩ := hr r φ hs hi F hF hn hf hb hv y hy
  let := v.normal
  refine ⟨v,fun Q _ => ?_⟩
  have hp := s.integral_poincare hx l hc M B g σ c T₀ v.model v.σ v.ι hf v.cover φ y hy D₀
    (fun p h ρ u hu i k => s.poincareLocalExpansion_of_reading M v.model p ρ l D₀
      (hv p h ρ u hu i k)) Q
  have hθ := s.thetaRepresentatives_of_poincare M v.model l D₀ _ _ v.σ v.eigen hp
  have hm := s.modelRepresentatives_of_theta M v.model l D₀ _ _ v.σ v.eigen hθ
  have hl := s.lawRepresentatives_of_model M v.model l D₀ _ _ v.σ v.eigen hm
  exact ⟨s.schemeRepresentatives_of_law M v.model l D₀ _ _ v.σ hl,
    ⟨.split (s.integral_lists hx l hc M B g σ c T₀ w d φ hs ha he hw v.σ v.ι hf v.cover y hy Q)⟩⟩

end Colmez.ChosenBottom.Stage
