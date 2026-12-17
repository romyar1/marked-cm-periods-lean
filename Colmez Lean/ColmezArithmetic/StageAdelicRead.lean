import ColmezArithmetic.StageAdelicColumns
import ColmezArithmetic.StageSingleGauge

/-!
# Direct expansions on the marked integral ball suffice

A rationally translated matrix is read under one extension of the
chosen finite embedding. Every integral combination of its columns
is the reading of the same combination of the short trace vectors.
-/
noncomputable section
open New New.Space New.Gf New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N] [PadicPlace l.N]
    (hι : ιₚ = complexToCp ι)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {Z : Type} [Fintype Z] (w : Z → ℂ) (d : Z → ∀ r, (s.arrowSpace r).finitePart)

def DirectAt : Prop :=
  ∀ ψ : s.Source hx l hc, ψ ∈ s.traceSource hx l hc (s.action hx l hc) →
    s.Prepared hx l hc ι ψ →
    ∀ p ∈ integralAbove (EndRows x) l.N,
      Nonempty (Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x)
        (s.rawRead hx l hc ι M B g σ w d ψ p (s.lastGauge hx l hc ι)))

variable {r : ℕ} (φ : Fin r → s.Source hx l hc)
    (hs : ∀ i, φ i ∈ s.traceSource hx l hc (s.action hx l hc) ∧ Short.IsShort s.rawShort (φ i).val)

include hι hs in
set_option maxHeartbeats 950000 in
theorem reads_values (ha : ArchSize a.Q x)
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w d)
    (hw : s.DirectAt hx l hc ι M B g σ w d)
    {L J : Type} [Field L] (ρ : L →+* PadicAlgCl l.N) (V : Matrix J (Fin r) L)
    (p : J → s.Points) (k : J → s.Output hx) (hp : ∀ j, p j ∈ integralAbove (EndRows x) l.N)
    (hv : ∀ q i, ρ (V q i) = ι (s.integral hx l hc M B g σ c T₀ (φ i) (p q) (k q))) :
    s.ReadsAt hx l hc ι (V.map ρ) := by
  refine s.reads_columns hx l hc ι hι φ (fun i => (hs i).2) _ ?_
  intro z hz q
  rw [s.combine_value hx l hc ι φ z (s.integral hx l hc M B g σ c T₀) ρ V (p q) (k q) q (hv q)]
  have hφ := s.combine_trace hx l hc φ z (s.action hx l hc) (fun i => (hs i).1)
  obtain ⟨hu⟩ := hw _ hφ hz _ (hp q)
  exact s.ordinary_entry hx l hc ι M B g σ c T₀ w d _ (p q) ha hφ he hu (k q)

end Colmez.ChosenBottom.Stage
