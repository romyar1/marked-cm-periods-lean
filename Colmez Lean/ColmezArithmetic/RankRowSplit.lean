import ColmezArithmetic.RankRowCut
import ColmezArithmetic.SeesawSplit

/-!
# Applying trace cancellation to the marked source

The split condition is reduced to invariance on the compact part of
the Bessel subgroup. The actual choice of residue translations has
the required order, and the marked source is linear in its input.
-/
noncomputable section
open New New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (u : s.ScalarAction hx l hc) (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)

theorem source_sub (φ ψ : s.Source hx l hc) :
    G.source t₀ (φ - ψ) = G.source t₀ φ - G.source t₀ ψ := by
  funext r
  simp only [source, sourceFn, Submodule.coe_sub, map_sub, Pi.sub_apply, mul_sub]

abbrev ResidueInvariant :=
  G.analytic.SplitInvariant (s.rowPlaces hx l hc) u.U (G.source t₀)

set_option maxHeartbeats 1000000 in
theorem split_of_invariant (hp : u.places = s.rowPlaces hx l hc)
    (hi : G.ResidueInvariant u t₀) : G.SplitZero u t₀ := by
  intro φ hφ
  have hn : 0 < l.N - 1 := Nat.sub_pos_of_lt l.terminal.prime.one_lt
  unfold traceSource at hφ
  rw [hp] at hφ
  exact @trace_vanishes s.L _ _ _ G.analytic ↥(s.Source hx l hc) (inferInstanceAs (AddCommGroup (s.Source hx l hc))) (inferInstanceAs (Module ℂ (s.Source hx l hc))) (s.rowPlaces hx l hc) u.U (G.source t₀) (l.N - 1) hn
    (fun w _ ↦ u.order w) (G.equivariant t₀) (G.source_sub t₀) hi φ hφ

end Colmez.ChosenBottom.Stage.GradedRow
