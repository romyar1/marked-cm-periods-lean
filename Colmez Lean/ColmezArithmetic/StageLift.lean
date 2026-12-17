import ColmezArithmetic.StageSelection
import ColmezArithmetic.RankPeriodComparison
import ColmezArithmetic.StageRational
import ColmezArithmetic.ShortField

/-!
# From a comparison on the simultaneous source to the kernel data

Choose short independent images over the complex numbers first. Only
then choose a normal field for all the evaluations, allowing a common
extension of the field on which the integral was constructed.
-/
noncomputable section
open New NumberField SharedLean.CM Module
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (P : AbsolutePeriod) (D₀ : Budget a)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)

/-- Descent and local geometry, with no rank or size assertion on
the image. The quantifier is over finite independent families. -/
def Descent (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val) →
    ∀ (L : IntermediateField ℚ ℂ), NumberField L → IsGalois ℚ L → galoisClosureC s.L ≤ L →
    (∀ i y j, (φ i).val.val y j ∈ L) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      (w : s.Realization hx l hc M B g D₀ U φ),
      B.Symbols (periodOn P M.ι) ∧
      ∀ i, C (φ i) = s.integral hx l hc M B g w.σ₀ w.c w.t (φ i)

/-- The common-scalar seesaw identity is only needed on the
simultaneous trace kernel. Its source is the actual Bessel period. -/
def Seesaw (ha : ArchSize a.Q x) (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∃ (q : s.UnfoldedPeriod hx l hc) (z : ℂ), ∀ φ ∈ s.traceSource hx l hc u,
    s.endpoint hx q.Y ha q.compact ((s.triangle q.Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8) (s.rieszPeriod hx l hc ha q φ)) = z • C φ

/-- The comparison and the arithmetic realization concern a single
iterated upper integral. No input selecting independent images occurs. -/
def Lift (ha : ArchSize a.Q x) : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) (t : s.Tensor hx l hc M B g σ₀ c),
    s.Seesaw hx l hc u ha (s.integral hx l hc M B g σ₀ c t) ∧
    s.Descent hx l hc M P D₀ u U (s.integral hx l hc M B g σ₀ c t)

set_option maxHeartbeats 850000 in
theorem kernel_of_lift (hcost : CoversFixed D₀) (ha : ArchSize a.Q x) (hf : 1 / 2 ≤ s.fractionKept l)
    (hU : DecayRange a U x) (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (h : s.Lift hx l hc M P D₀ u U ha) :
    ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock),
      B.Symbols (periodOn P M.ι) ∧
      Nonempty (s.KernelImages hx l hc (s.levels hx l hc) M B g D₀) := by
  obtain ⟨B₀, g₀, σ₀, c, t, ⟨q, z, eq⟩, hd⟩ := h
  have v := s.period_of_sums hx l hc ha q u (s.integral hx l hc M B₀ g₀ σ₀ c t) z eq
  obtain ⟨_, r, φ, hr, hs, hi⟩ :=
    s.rank_short hx l hc u ha hf (s.integral hx l hc M B₀ g₀ σ₀ c t)
      (s.comparison_of_period hx l hc u _ ha v)
  obtain ⟨L, hn, hg, he, hφ⟩ := Short.common_field (K := (s.levels hx l hc).L 0)
    (κ := (s.diagram hx).input) (e := (s.diagram hx).sourceTwist 0)
    (B := s.rawShort) φ (fun i => (hs i).2)
  obtain ⟨B, g, w, hb, he⟩ := hd r φ hs L hn hg he hφ hi
  rw [funext he] at hi
  exact ⟨B, g, hb, ⟨s.kernel_of_realization hx l hc M B g D₀ U φ w hcost hU hj hr (fun i => (hs i).2) hi⟩⟩

end Colmez.ChosenBottom.Stage
