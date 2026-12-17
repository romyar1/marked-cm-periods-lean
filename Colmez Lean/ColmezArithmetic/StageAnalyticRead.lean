import ColmezArithmetic.StageIntegralRead
import ColmezArithmetic.GoodPoweredMatrices

/-!
# Nonterminal comparison in an enlarged principal chart

The common field and its action on the marked directions are chosen
before passing to any place. The same principal frame on that model
provides all the local comparisons, with its tensor power allowed
to vary with the edge. The enlarged chart preserves every comparison
of the original model with a bottom model.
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
    [W : WeilData s.L] (σ : B.L →+* ℂ) (z : ℂ)

set_option maxHeartbeats 850000 in
def AnalyticExtension (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) : Prop :=
  ∀ (r : ℕ) (φ : Fin r → s.Source hx l hc),
    (∀ i, φ i ∈ s.traceSource hx l hc (s.action hx l hc) ∧ Short.IsShort s.rawShort (φ i).val) →
    LinearIndependent ℂ (fun i => C (φ i)) →
    ∀ (F : IntermediateField ℚ ℂ), NumberField F → IsGalois ℚ F →
      galoisClosureC s.L ≤ F → galoisClosureC B.L ≤ F →
      (∀ i p k, (φ i).val.val p k ∈ F) →
      ∀ y : Fin r → s.Points → s.Output hx → F, (∀ i p k, (y i p k : ℂ) = C (φ i) p k) →
      ∃ (B' : CMModel (ω.comp M.ι) (s.field.induce S)) (_ : IsGalois ℚ B'.L)
          (e : B'.Eigenchart) (g' : B'.Fock) (σ' : B'.L →+* ℂ) (ι : F →ₐ[ℚ] B'.L)
          (P : s.PrincipalFrames M B' g' σ' e),
        P.Control ∧ (∀ x, σ' (ι x) = x) ∧ s.direction M B' g' σ' = s.direction M B g σ ∧
          P.coefficient σ' = z ∧
          (∀ A₀ : CMModel (ω.comp j) S, M.Transfers B A₀ → M.Transfers B' A₀) ∧
          ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ρ : B'.L →+* PadicAlgCl p.val,
            ∀ u ∈ integralAbove (EndRows x) p.val, ∀ i k,
              P.PoweredMatrices p ρ l D₀ (ρ (ι (y i u k)))

set_option maxHeartbeats 1250000 in
theorem read_of_analytic (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (h : s.AnalyticExtension hx l hc M D₀ B g σ z C) :
    s.ReadExtension hx l hc M D₀ B g σ z C := by
  intro r φ hs hi F hF hn hf hb hv y hy
  obtain ⟨B',hg,e,g',σ',ι,P,hd,he,ht,hc',htrans,hh⟩ := h r φ hs hi F hF hn hf hb hv y hy
  exact ⟨⟨B',e,g',σ',ι,he,ht,P.coefficient,hc',P.level_one hd,htrans⟩,fun p hp ρ u hu i k =>
    P.readingLocalExpansion_of_powered p ρ l D₀ hj (hh p hp ρ u hu i k)⟩

end Colmez.ChosenBottom.Stage
