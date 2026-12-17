import ColmezArithmetic.StageTerminalLabel

/-!
# From the full input vector to an adapted entry of the integral

The input vector is read over the complex numbers. The adapted model
is allowed to be an independent enlargement.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (g : InfinitePlace s.L → GL (EndRows x) (PadicAlgCl l.N))
    (X : InfinitePlace s.L → GL (Rows x (s.diagram hx).m) (PadicAlgCl l.N))

def blockCondition : Prop :=
  ∀ i, (X i).val = New.GL.blockScalar (fun _ : InfinitePlace s.L => s.lastRow hx)
    (fun j => (g j).val) (fun j =>
      (Terminal.lastUnit (ι.toRingHom.comp (New.Φ j)) (s.branch hx l hc).restrictionFactor).val) i

set_option maxHeartbeats 1200000 in
theorem branch_adapted (hg : s.blockCondition hx l hc ι g X)
    (v : s.Input hx (s.diagram hx).m → ℂ) (u : s.Output hx → ℂ)
    (hu : u = s.branchScalar hx l hc • ((s.branch hx l hc).B.map (Int.cast : ℤ → ℂ) *ᵥ v))
    (hv : Nonempty (DirectFamily l.N (m x / 2) s.f (b a.Q x)
      (weylRep (s.diagram hx).input (s.diagram hx).twist X *ᵥ (ι ∘ v)))) (q : s.Output hx) :
    s.AdaptedEntry hx l hc M B
      ((weylRep (s.diagram hx).output (s.diagram hx).twist g *ᵥ (ι ∘ u)) q) := by
  obtain ⟨ρ,hρ⟩ := s.terminal_embedding l ι M B
  refine ⟨ρ,g,X,ι ∘ v,q,?_,hv,?_⟩
  · intro i
    simp only [adaptedLast,hρ]
    exact hg i
  · rw [hu,s.terminal_restrict hx l hc ι M B hρ v]
    rfl

end Colmez.ChosenBottom.Stage
