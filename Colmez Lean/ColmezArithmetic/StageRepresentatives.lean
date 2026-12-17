import ColmezArithmetic.StageIntegralForm
import ColmezArithmetic.WeylRepresentatives
import ColmezArithmetic.ShortField

/-!
# Moving the evaluation points of the upper integral

The choice depends on the rational prime only. The normal field
contains all conjugates of the stage field. It is allowed to be
enlarged again for the geometric comparison.
-/
noncomputable section
open New New.Space New.Gf NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (σ₀ : L →+* ℂ) {F : IntermediateField ℚ ℂ} (α : F →ₐ[ℚ] L)
    (hF : galoisClosureC s.L ≤ F) (hα : ∀ x, σ₀ (α x) = x)
    {r : ℕ} (φ : Fin r → s.Source hx l hc) (y : Fin r → s.Points → s.Output hx → F)
    (hy : ∀ i p k, (y i p k : ℂ) = s.integral hx l hc M B g σ c T₀ (φ i) p k)

include hF hα hy in
set_option maxHeartbeats 1100000 in
theorem move_integral (Q : Finset s.Points) (p : ℕ) [Fact p.Prime] :
    ∃ (W : Matrix (↥Q × s.Output hx) (↥Q × s.Output hx) L)
        (g₀ : (↥Q) → s.Points),
      (W.map (conjugateAt σ₀))ᵀ * tensorGram L (s.tensor hx Q) * W =
        tensorGram L (s.tensor hx Q) ∧
      (∀ q, g₀ q ∈ integralAbove (EndRows x) p) ∧
      W * evaluationMatrix (fun i u k => α (y i u k)) Q =
        Matrix.of fun q i => α (y i (g₀ q.1) q.2) := by
  let η (t : InfinitePlace s.L) : s.L →+* L :=
    α.toRingHom.comp ((New.Φ t).codRestrict F.toSubring
      (fun z => hF (mem_galoisClosureC s.L (New.Φ t) z)))
  have hη (t : InfinitePlace s.L) : σ₀.comp (η t) = New.Φ t :=
    RingHom.ext fun z => hα ⟨New.Φ t z,hF (mem_galoisClosureC s.L (New.Φ t) z)⟩
  apply Arch.integral_representatives σ₀ η hη _ Q
    (fun i => s.integralForm hx l hc M B g σ c T₀ (φ i)) _ p
  intro i u k
  rw [hα,hy,s.integral_form]

end Colmez.ChosenBottom.Stage
