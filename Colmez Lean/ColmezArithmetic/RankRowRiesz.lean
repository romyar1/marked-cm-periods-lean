import ColmezArithmetic.RankGeometricRow

/-!
# The starting integral of the marked analytic row

The source on the marked grading is the original coefficient restricted
along the equality of Bessel subgroups. The Riesz identity at level zero
then holds with precisely the measures used by the unfolding recursion.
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
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign G.Y))

abbrev levelsAt (r : ℕ) : Subgroup (Gf s.L (G.analytic.Y r)) :=
  (s.characters hx l hc).𝔪.levelOfSubgroup ⊥

def source (φ : s.Source hx l hc) (r : (G.analytic.grading 0 (Nat.zero_le _)).besselGroup) : ℂ :=
  G.initial.sourceFn t₀ φ.val (markedBessel G.initial (s.rowCompact hx 0) r)

theorem equivariant (φ : s.Source hx l hc) :
    (G.analytic.grading 0 (Nat.zero_le _)).IsEquivariant (G.source t₀ φ) :=
  marked_equivariant G.initial (s.rowCompact hx 0)
    (isEquivariant_sourceFn G.initial (stage_string_odd hx) t₀ φ.val)

def start (g : GInf s.L (s.initialSign G.Y)) : ∀ r, GInf s.L (G.analytic.signs r)
  | 0 => g
  | _+1 => 1

abbrev periodMap : s.Source hx l hc →ₗ[ℂ] (s.triangle G.Y).Forms 0 0 :=
  ((s.triangle G.Y).level (s.characters hx l hc).𝔪 0).subtype.comp
    (s.lowerPeriod hx l hc G.Y ha G.initial t₀ (g,1))

set_option maxHeartbeats 1200000 in
theorem initial_integral (φ : s.Source hx l hc)
    (z : ((s.triangle G.Y).space 0 0).Form (star ((s.triangle G.Y).kernel 0))) (hz : HasLevel z (G.levelsAt 0)) :
    (∫ h, z h * G.periodMap ha t₀ g φ h ∂((s.triangle G.Y).space 0 0).quotMeasure) =
      rowPeriod (withSource G.analytic (G.source t₀ φ)) (G.start g) 1 0 (Nat.zero_le _) z := by
  let y : (s.triangle G.Y).Forms 0 0 := ⟨star z.val, by
    have h := z.2.conj
    rw [star_star] at h
    exact h⟩
  have hy : HasLevel y (G.levelsAt 0) := fun u hu h ↦ congrArg star (hz u hu h)
  have hy' : y ∈ (s.triangle G.Y).level (s.characters hx l hc).𝔪 0 :=
    mem_levelSpace_formRep_iff.mpr hy
  have hh := s.lowerPeriod_pair hx l hc G.Y ha G.initial t₀ (g,1) φ ⟨y,hy'⟩
  have hstar (h : New.G s.L (s.initialSign G.Y)) : star (y h) = z h := star_star _
  have he : (∫ h, z h * G.periodMap ha t₀ g φ h ∂((s.triangle G.Y).space 0 0).quotMeasure) =
      ⟪(⟨y,hy'⟩ : (s.triangle G.Y).level (s.characters hx l hc).𝔪 0),
        s.lowerPeriod hx l hc G.Y ha G.initial t₀ (g,1) φ⟫_ℂ := by
    change _ = ∫ h, star (y h) * G.periodMap ha t₀ g φ h ∂((s.triangle G.Y).space 0 0).quotMeasure
    simp only [hstar]
  refine he.trans (hh.trans ?_)
  change (∫ r : G.initial.besselGroup, G.initial.sourceFn t₀ φ.val r *
    star (y (r.val * (g,1))) ∂G.initial.besselMeasure) = _
  simp only [hstar]
  exact (marked_integral G.initial (s.rowCompact hx 0)
    (fun r ↦ G.initial.sourceFn t₀ φ.val r * z (r.val * (g,1)))).symm

end Colmez.ChosenBottom.Stage.GradedRow
