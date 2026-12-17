import ColmezArithmetic.RankRowEnd

/-!
# Reading the final compact coefficient

The change from the analytic length to the number of arrows does
not change the Weyl action. At a relabelled finite point the endpoint
map is exactly the Schur change of the algebraic value.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc) (ha : ArchSize a.Q x)

private def rowsAt (hx : 8 ≤ x) {r : ℕ} (hr : r = m x) : RowIndex x r ≃ EndRows x := by
  subst r
  exact endpointRows x hx

abbrev finalRows : G.analytic.Y (G.analytic.len + 1) ≃ EndRows x := rowsAt hx G.length_eq

include ha in
theorem final_parameter : IsHCParam (s.diagram hx).output (s.diagram hx).twist
    ((s.triangle G.Y).param 0 (G.analytic.len+1)) := by
  rw [G.length_eq]
  exact s.endpoint_parameter hx G.Y ha

private theorem readAt {r : ℕ} (hr : r = m x)
    [hstd : ((s.triangle G.Y).space 0 r).IsStd]
    (hp : IsHCParam (s.diagram hx).output (s.diagram hx).twist ((s.triangle G.Y).param 0 r))
    (w : (s.triangle G.Y).Forms 0 r) (g : Gf s.L (RowIndex x r)) :
    G.endpointAt ha hr w (renamePoint (rowsAt hx hr) g) =
      renameRows (s.diagram hx).output (rowsAt hx hr)
        ((((s.triangle G.Y).space 0 r).toAlgForm hp w).val g) := by
  subst r
  change renameRows (s.diagram hx).output (endpointRows x hx)
    ((((s.triangle G.Y).space 0 (m x)).toAlgForm hp w).val
      ((renamePoint (endpointRows x hx)).symm (renamePoint (endpointRows x hx) g))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem terminal_read (w : (s.triangle G.Y).Forms 0 (G.analytic.len + 1))
    (g : Gf s.L (G.analytic.Y (G.analytic.len + 1))) :
    letI := G.terminal_std
    G.terminalMap ha w (renamePoint G.finalRows g) =
      renameRows (s.diagram hx).output G.finalRows
        (((G.analytic.space (G.analytic.len + 1)).toAlgForm (G.final_parameter ha) w).val g) := by
  let : ((s.triangle G.Y).space 0 (G.analytic.len + 1)).IsStd := G.terminal_std
  exact G.readAt ha G.length_eq (G.final_parameter ha) w g

end Colmez.ChosenBottom.Stage.GradedRow
