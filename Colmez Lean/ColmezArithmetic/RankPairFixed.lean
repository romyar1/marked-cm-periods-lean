import ColmezArithmetic.RankMovedPoint
import ColmezArithmetic.RankPairSplit

/-!
# The split lattice fixes the outgoing moved finite point

A split at the terminal prime fixes the last translated point
indicator, independently of all earlier coordinates. Equivariance of
the finite two-edge evaluation then gives exactly the tensor equation
used in the trace argument.
-/
noncomputable section
open New New.Exchange New.Seesaw New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)
    (ev : G.Evaluation)

def lowerOutgoing (j : ℕ) (hj : 2*(j+1) ≤ G.analytic.len) (w : FinPlace s.L) :
    Module.End ℂ (G.LowerData (2*j+1)) :=
  liftWeilFin (pointChar (s := s) (hx := hx) (l := l) (hc := hc) (2*j+1))
    (1, (G.analytic.grading (2*(j+1)) hj).inclXFin
      (scalarFin (G.analytic.X (2*(j+1)) ⊕ Unit)
        (s.residueScalar l (s.branch hx l hc).z (s.branch hx l hc).norm w)))

set_option maxHeartbeats 1100000 in
theorem movedPoint_fixed (j : ℕ) (hj : 2*(j+1) ≤ G.analytic.len) (w : FinPlace s.L)
    (hw : w ∈ s.rowPlaces hx l hc) (y : ∀ i, Gf s.L (G.analytic.Y i))
    (hsp : (G.analytic.grading (2*(j+1)) hj).LatticeSplitsAt w (y (2*(j+1)))) :
    G.lowerOutgoing j hj w (G.movedPoint (rowClasses G.analytic G.levelsAt y) (2*j+1)) =
      G.movedPoint (rowClasses G.analytic G.levelsAt y) (2*j+1) := by
  let C := s.characters hx l hc
  obtain ⟨h₁,h₂⟩ := s.terminal_away hx l hc w hw
  obtain ⟨hi,hs⟩ := s.residueScalar_support l _ (s.branch hx l hc).norm w hw
  have hw' : w.IsSplit := fun h ↦ (s.row_split hx l hc).star_notMem w hw (h.symm ▸ hw)
  have ha := (C.u.left_weight (o a.Q x) (R x ^ 8) (2*j+1+1)
    (Fintype.card (G.analytic.Y (2*j+1)))).charUnramifiedAt
      (C.u.off_pow _ w h₁) (C.u.off_pow _ (star w) h₂)
  rw [G.movedPoint_apply y (2*j+1), ite_eq_left (show 2*j+1+1 ≤ G.analytic.len from hj)]
  exact split_residue_fixed C.𝔪 (G.analytic.space (2*j+1)) (G.analytic.space (2*(j+1)))
    (pointDatum C.𝔪.ResidueRing) hsp hw' h₁ h₂ (a := C.u.μ (o a.Q x) (R x ^ 8) (2*j+1+1))
    ha hi hs (y (2*j+1))

def EvaluationEquivariant : Prop :=
  ∀ j (hj : 2*(j+1) ≤ G.analytic.len), ∀ w ∈ s.rowPlaces hx l hc,
    ∀ (Φ : G.LowerData (2*j)) (Ψ : G.LowerData (2*j+1)),
    ev j (arrowProduct Φ.val (G.lowerOutgoing j hj w Ψ).val) =
      s.outgoing hx l hc M B g σ₀ j w (ev j (arrowProduct Φ.val Ψ.val))

set_option maxHeartbeats 900000 in
theorem outgoing_of_evaluation (h : G.EvaluationEquivariant M B g σ₀ ev) :
    G.OutgoingFixed M B g σ₀ (G.evaluated ev) := by
  intro j hj w hw y hsp
  have he := h j hj w hw (G.movedPoint (rowClasses G.analytic G.levelsAt y) (2*j))
    (G.movedPoint (rowClasses G.analytic G.levelsAt y) (2*j+1))
  rw [G.movedPoint_fixed j hj w hw y hsp] at he
  exact he.symm

end Colmez.ChosenBottom.Stage.GradedRow
