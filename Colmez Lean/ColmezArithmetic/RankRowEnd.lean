import ColmezArithmetic.RankGeometricRow
import ColmezArithmetic.RankEndpoint
import ColmezArithmetic.SeesawTerminal

/-!
# The empty string at the final test

The final space of the marked analytic row is standard, hence admits
the empty-string grading. Transporting its compact realization across
the equality of lengths identifies the integral chain with precisely
the principal chain used in the rank theorem.
-/
noncomputable section
open New New.Space New.Grading NumberField SharedLean.CM MeasureTheory
open scoped Classical InnerProductSpace
namespace Colmez.RankFilling

def emptyGrade {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {V : Space E ι ε} (h : V.IsStd)
    {N : E} (hN : N ≠ 0 ∧ star N = N) (n : ℕ) (hn : n = 0) :
    Grading V N ι n := by
  subst n
  exact {
    indexEquiv := Equiv.sumEmpty ι (Fin 0)
    gram_eq := h.std_induction (funext₂ (by simp [gradedGram, Matrix.one_apply]))
    N_ne_zero_and_star_eq := hN
    genericConst := ⟨1,by simp⟩ }

end Colmez.RankFilling
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc) (ha : ArchSize a.Q x)

theorem length_eq : G.analytic.len + 1 = m x := Nat.sub_add_cancel (m_pos x)

theorem terminal_std : (G.analytic.space (G.analytic.len + 1)).IsStd := by
  rw [G.length_eq]
  exact s.endpoint_standard G.Y G.compact

def finalGrade : Grading (G.analytic.space (G.analytic.len + 1)) G.analytic.N
    (G.analytic.Y (G.analytic.len + 1)) (G.analytic.len - (G.analytic.len + 1)) :=
  emptyGrade G.terminal_std G.initial.N_ne_zero_and_star_eq _ (by omega)

def endpointAt {r : ℕ} (hr : r = m x) :
    (s.triangle G.Y).Forms 0 r →ₗ[ℂ] s.outputSpace hx := by
  subst r
  exact s.endpoint hx G.Y ha G.compact

abbrev terminalMap := G.endpointAt ha G.length_eq

private theorem weighted_end (φ : (s.triangle G.Y).level (s.characters hx l hc).𝔪 0)
    {r : ℕ} (hr : r = m x) :
    G.endpointAt ha hr
      (weighted ((s.triangle G.Y).up (s.characters hx l hc).u (o a.Q x) (R x ^ 8))
        (Triangle.index (Start (k x) (m x)) (Fin (Scales.t x)) (s.characters hx l hc).𝔪) 0 r φ.val) =
    s.endpoint hx G.Y ha G.compact ((s.triangle G.Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8) φ) := by
  subst r
  rfl

set_option maxHeartbeats 1200000 in
theorem endpoint_forward (φ : (s.triangle G.Y).level (s.characters hx l hc).𝔪 0) :
    G.terminalMap ha (forwardForms G.analytic.space G.analytic.char G.analytic.datum
      (fun i ↦ stdLevelIndex (Triangle.J (Start (k x) (m x)) (Fin (Scales.t x))
        (s.characters hx l hc).𝔪 i)) (s.triangle G.Y).kernel φ.val (G.analytic.len + 1)) =
    s.endpoint hx G.Y ha G.compact ((s.triangle G.Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8) φ) := by
  refine (congrArg (G.terminalMap ha) ((s.triangle G.Y).forward_forms G.geometry
    (s.rowAuxiliary hx l hc) (o a.Q x) (R x ^ 8) φ.val (G.analytic.len + 1))).trans ?_
  exact G.weighted_end ha φ G.length_eq

end Colmez.ChosenBottom.Stage.GradedRow
