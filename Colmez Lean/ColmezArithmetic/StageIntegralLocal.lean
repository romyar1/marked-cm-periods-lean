import ColmezArithmetic.StageRepresentatives
import ColmezArithmetic.GoodPoincareData

/-!
# Local comparisons need only integral arguments

The same family of rational left translates serves for every reading
over the rational prime, including the conjugate reading.
-/
noncomputable section
open New New.Space New.Gf NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    (B' : CMModel (ω.comp M.ι) (s.field.induce S)) [IsGalois ℚ B'.L]
    (σ₀ : B'.L →+* ℂ) {F : IntermediateField ℚ ℂ} (α : F →ₐ[ℚ] B'.L)
    (hF : galoisClosureC s.L ≤ F) (hα : ∀ x, σ₀ (α x) = x)
    {r : ℕ} (φ : Fin r → s.Source hx l hc) (y : Fin r → s.Points → s.Output hx → F)
    (hy : ∀ i p k, (y i p k : ℂ) = s.integral hx l hc M B g σ c T₀ (φ i) p k)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

include hF hα hy in
set_option maxHeartbeats 950000 in
theorem integral_poincare (D₀ : Budget a)
    (he : ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ρ : B'.L →+* PadicAlgCl p.val,
      ∀ u ∈ integralAbove (EndRows x) p.val, ∀ i k,
        s.PoincareLocalExpansion M B' p ρ l D₀ (ρ (α (y i u k))))
    (Q : Finset s.Points) :
    s.PoincareRepresentatives M B' l D₀ (s.tensor hx Q)
      (evaluationMatrix (fun i u k => α (y i u k)) Q) σ₀ := by
  intro p hp ι
  obtain ⟨W,q,hW,hq,hV⟩ := s.move_integral hx l hc M B g σ c T₀ σ₀ α hF hα φ y hy Q p.val
  refine ⟨W,hW,fun ρ _ j i => ?_⟩
  rw [hV]
  exact he p hp ρ _ (hq j.1) i j.2

end Colmez.ChosenBottom.Stage
