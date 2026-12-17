import ColmezArithmetic.StageThetaGlue
import ColmezArithmetic.TerminalAggregate

/-!
# The whole terminal tensor before branching

The direct class-sum hypothesis is made only on the sum of the
translated pure tensors. Joint level invariance is needed for that sum
and no invariance of the individual summands is assumed.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)

variable {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (i : ∀ r, X r ⊕ Unit ≃ Rows x r) (g : ∀ r, Gf s.L (Rows x r))
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]


variable (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (f : B.Fock)
    (σ : B.L →+* ℂ)
    {Z : Type} [Fintype Z] (c : Z → ℂ) (d : Z → ∀ r, (s.arrowSpace r).finitePart)
    (φ : s.Source hx l hc)

local notation "Φₜ" => s.rowRep hx l ι i g (2 * (m x / 2))

def gluedTotal : Φₜ :=
  ∑ z, c z • s.gluedForms hx l hc ι i g (s.thetaEdges hx l hc ι i g M B f σ (d z)) φ

def directTotal : Φₜ :=
  ∑ z, c z • s.directForms hx l hc ι i g (s.thetaEdges hx l hc ι i g M B f σ (d z)) φ

set_option maxHeartbeats 900000 in
theorem theta_sum_glue (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc)) :
    s.gluedTotal hx l hc ι i g M B f σ c d φ =
      s.gluingScalar hx l hc ι X • s.directTotal hx l hc ι i g M B f σ c d φ := by
  unfold gluedTotal directTotal
  apply sum_glue
  exact fun z => s.theta_glue hx l hc ι i g M B f σ (d z) hφ

set_option maxHeartbeats 1250000 in
def family_of_theta (ha : ArchSize a.Q x) (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc))
    {J : Type} (ev : Φₜ →ₗ[ℂ] (J → ℂ))
    (G : (J → PadicAlgCl l.N) →ₗ[PadicAlgCl l.N] (J → PadicAlgCl l.N))
    (w : Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x)
      (G (ι ∘ ev (s.directTotal hx l hc ι i g M B f σ c d φ)))) :
    DirectFamily l.N (m x / 2) s.f (b a.Q x)
      (G (ι ∘ ev (s.gluedTotal hx l hc ι i g M B f σ c d φ))) :=
  w.glued ι.toRingHom (s.pairingScalar hx l hc ι X) (s.commutation hx l hc ι X)
    (fun r => Fintype.card (X (2*r + 1) ⊕ Unit)) (s.pairingScalar_norm hx l hc ι ha)
    (fun r _ => s.commutation_norm hx l hc ι i r)
    (eval_glue ι.toRingHom ev G (s.theta_sum_glue hx l hc ι i g M B f σ c d φ hφ))

end Colmez.ChosenBottom.Stage
