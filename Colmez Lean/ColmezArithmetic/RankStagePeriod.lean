import ColmezArithmetic.RankPeriod
import ColmezArithmetic.StageComparison
import Lib.Adelic.AutomorphicForms.Cuspidality

/-!
# The actual source and principal target of the Bessel map

The separation estimates give the discrete-series kernel at the
initial vertex. In particular the principal test space is finite
dimensional, so the period is represented there without any
additional projection or finite-dimensionality assumption.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Fintype MeasureTheory
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)

include hx ha in
theorem lower_matches : (s.triangle Y).Matches (o a.Q x) (R x ^ 8) (m x) := by
  have hk : Even (k x) := even_iff_two_dvd.mpr ⟨_, (half_ranks hx).1.symm⟩
  have hm : Even (m x) := even_iff_two_dvd.mpr ⟨_, (half_edges hx).1.symm⟩
  have hgap := ha.lower_gap
  have hb := start_odd hk (by have := (k_bounds (by omega : 4 ≤ x)).1; omega) hm
  have ht : Odd (card (Fin (Scales.t x))) := by
    rw [card_fin, Nat.odd_iff]
    have := (half_ranks hx).2
    omega
  rw [← start_card] at hgap
  exact fromRow_matches Y (initial_list hk ha.lower_offset (by omega)) hb ht hgap

include ha in
theorem principal_finite :
    Module.Finite ℂ ((s.triangle Y).level (s.characters hx l hc).𝔪 0) := by
  have : Nonempty (Start (k x) (m x)) := card_pos_iff.mp (by
    rw [start_card]; have := m_pos x; omega)
  have h := (s.triangle Y).edge_up (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
    (s.lower_matches hx Y ha) 0 0 (m_pos x)
  exact ((s.triangle Y).space 0 0).finite_levelSpace ((h.1 false).1)
    ⟨(s.characters hx l hc).𝔪.levelOfSubgroup ⊥, IsLevel.isOpen⟩

abbrev InitialGrading :=
  Grading ((s.triangle Y).space 0 0) (l.N : s.L) (Rows x 0) (m x - 1)

abbrev initialSign := rowSign (Fin (Scales.t x)) (s.triangle Y).label 0 0

variable (F : s.InitialGrading l Y) (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
    (g : G s.L (s.initialSign Y))

private theorem string_odd {y : ℕ} (hy : 8 ≤ y) : Odd (m y - 1) := by
  have := (half_edges hy).1
  have := m_pos y
  rw [Nat.odd_iff]
  omega

/-- The Poincaré representative of the adelic Bessel period, restricted
to the actual source level at rank zero. -/
def lowerPeriod : s.Source hx l hc →ₗ[ℂ] (s.triangle Y).level (s.characters hx l hc).𝔪 0 :=
  let := s.principal_finite hx l hc Y ha
  (period F (string_odd hx) t₀ g ((s.triangle Y).kernels 0 0 false)
    ((s.characters hx l hc).𝔪.levelOfSubgroup ⊥)).comp (s.sourceSpace hx l (s.levels hx l hc)).subtype

theorem lowerPeriod_pair (φ : s.Source hx l hc) (y : (s.triangle Y).level (s.characters hx l hc).𝔪 0) :
    ⟪y, s.lowerPeriod hx l hc Y ha F t₀ g φ⟫_ℂ =
      ∫ r : F.besselGroup, F.sourceFn t₀ φ.val r * star (y.val (r.val * g)) ∂F.besselMeasure := by
  let := s.principal_finite hx l hc Y ha
  exact period_pair F (string_odd hx) t₀ g _ _ φ.val y

end Colmez.ChosenBottom.Stage
