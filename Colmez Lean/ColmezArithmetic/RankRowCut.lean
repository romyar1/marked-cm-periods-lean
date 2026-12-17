import ColmezArithmetic.RankTriangleCut
import ColmezArithmetic.RankRowEnd
import ColmezArithmetic.RankRowRiesz
import ColmezArithmetic.RankRowStandard

/-!
# From the unrestricted top pairing to the finite sum

The compact coset sets, arrows, dual arrows, first period and
geometric support implication are those of the fixed marked row.
A single scalar suffices for its entire simultaneous trace kernel.
-/
noncomputable section
open New New.Space New.Grading NumberField SharedLean.CM MeasureTheory
open scoped Classical InnerProductSpace
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc) (ha : ArchSize a.Q x)
    (u : s.ScalarAction hx l hc)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign G.Y))

abbrev Tuples := ∀ r, Gf s.L (G.analytic.Y r) ⧸ G.levelsAt r
abbrev Final := (s.triangle G.Y).Forms 0 (m x - 1 + 1)

def compactCosets (r : ℕ) : Finset (Gf s.L (G.analytic.Y r) ⧸ G.levelsAt r) :=
  (adelic_cut (G.levelsAt r)).choose

theorem compactCosets_iff (r : ℕ) (y : Gf s.L (G.analytic.Y r)) :
    (y : Gf s.L (G.analytic.Y r) ⧸ G.levelsAt r) ∈ G.compactCosets r ↔
      y ∈ stdLevel s.L (G.analytic.Y r) := (adelic_cut (G.levelsAt r)).choose_spec y

abbrev initialClass : G.Tuples := rowClasses G.analytic G.levelsAt 1

def tensorSum {V : Type*} [AddCommGroup V] (d : G.Tuples → V) : V :=
  cutSum G.compactCosets d (List.range' 1 G.analytic.len) G.initialClass

def SplitZero : Prop :=
  ∀ φ ∈ s.traceSource hx l hc u,
    (withSource G.analytic (G.source t₀ φ)).VanishesAtSplit (s.rowPlaces hx l hc)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (d : G.Tuples → V)
    (ev : V →ₗ[ℂ] s.Source hx l hc →ₗ[ℂ] G.Final)

def TopPairing : Prop :=
  ∃ A : (∀ i, GInf s.L (G.analytic.signs i)) → ℂ,
    ∀ ξ y φ (w : G.Final),
      (∫ h, (withSource G.analytic (G.source t₀ φ)).unfoldStage ξ y
          G.analytic.len le_rfl G.finalGrade h * star (w h) ∂G.finalGrade.ratBessel.quotMeasure) =
        A ξ * ⟪w, ev (d (rowClasses G.analytic G.levelsAt y)) φ⟫_ℂ

set_option maxHeartbeats 1700000 in
theorem comparison_sum (hs : G.SplitZero u t₀) (ht : G.TopPairing t₀ d ev) :
    s.EndpointComparison hx l hc u ha ((G.terminalMap ha).comp (ev (G.tensorSum d)))
      G.Y G.initial G.compact t₀ g := by
  have : Nonempty (Start (k x) (m x)) := Fintype.card_pos_iff.mp (by
    rw [start_card]; have := m_pos x; omega)
  have hM : (s.triangle G.Y).Matches (o a.Q x) (R x ^ 8) (m x - 1 + 1) := by
    rw [Nat.sub_add_cancel (m_pos x)]
    exact s.lower_matches hx G.Y ha
  obtain ⟨A,hA⟩ := ht
  let W := ↥(s.Source hx l hc)
  have hcut := @Triangle.filled_cut s.L (Start (k x) (m x)) (Fin (Scales.t x)) _ _ _ _ _ _ _
    (s.triangle G.Y) (s.characters hx l hc).𝔪 (m x - 1) G.geometry (s.rowAuxiliary hx l hc)
    (o a.Q x) (R x ^ 8) W V (inferInstanceAs (AddCommGroup W)) (inferInstanceAs (Module ℂ W))
    (inferInstanceAs (AddCommGroup V)) (inferInstanceAs (Module ℂ V)) this
  obtain ⟨c,he⟩ := hcut hM G.compactCosets G.compactCosets_iff G.finalGrade A (G.start g)
    (s.traceSource hx l hc u) (G.periodMap ha t₀ g) (G.source t₀) (G.equivariant t₀)
    (fun φ hφ ↦ G.bounded _ (hs φ hφ)) d ev (fun φ _ ↦ G.initial_integral ha t₀ g φ) hA
  refine ⟨c, fun φ hφ ↦ ?_⟩
  refine (G.endpoint_forward ha (s.lowerPeriod hx l hc G.Y ha G.initial t₀ (g,1) φ)).symm.trans ?_
  exact (congrArg (G.terminalMap ha) (he φ hφ)).trans (map_smul (G.terminalMap ha) c _)

end Colmez.ChosenBottom.Stage.GradedRow
