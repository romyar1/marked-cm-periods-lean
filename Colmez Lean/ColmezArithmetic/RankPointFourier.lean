import ColmezArithmetic.RankCompactTuples
import ColmezArithmetic.SeesawCombination

/-!
# Fourier expansion for the actual finite tuple

For every residue matrix tuple and every lower edge, expand its moved
point indicator into translates of the vacuum by lifts of residue
frequencies. Neither the displacement list nor its denominator depends
on the tuple. All conjugate absolute values are bounded simultaneously.
-/
noncomputable section
open New New.Seesaw New.Exchange New.Space Fintype New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)


abbrev Frequencies (i : ℕ) := G.analytic.Y (i+1) × G.analytic.Y i → (s.characters hx l hc).𝔪.ResidueRing

def liftFrequency (i : ℕ) (d : G.Frequencies i) :
    G.analytic.Y (i+1) × G.analytic.Y i → Ô s.L :=
  ((s.characters hx l hc).𝔪.reduction_surjective.comp_left d).choose

theorem liftFrequency_spec (i : ℕ) (d : G.Frequencies i) :
    (s.characters hx l hc).𝔪.reduction ∘ G.liftFrequency i d = d :=
  ((s.characters hx l hc).𝔪.reduction_surjective.comp_left d).choose_spec

abbrev lowerHom (i : ℕ) := (G.analytic.space i).hom (G.analytic.space (i+1))

def shiftedVacuum (i : ℕ) (d : G.Frequencies i) : 𝒮 (G.lowerHom i) :=
  (G.lowerHom i).finHeisenbergOp (residueDisplacement (s.characters hx l hc).𝔪 (G.liftFrequency i d))
    (G.lowerHom i).vacElem

set_option maxHeartbeats 900000 in
theorem movedPoint_fourier (u : G.ResidueTuples) (i : ℕ) :
    ∃ a : G.Frequencies i → ℂ,
      (∀ d, IsIntegral ℤ ((card (s.characters hx l hc).𝔪.ResidueRing : ℂ) ^
        (card (G.analytic.Y (i+1)) * card (G.analytic.Y i)) * a d)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ d, ‖σ (a d)‖ = 1) ∧
      (G.movedPoint (G.classes u) i).val = ∑ d, a d • G.shiftedVacuum i d := by
  let C := (s.characters hx l hc).u
  let k' : stdLevel s.L (G.analytic.Y (i+1)) :=
    if i+1 ≤ G.analytic.len then G.representatives u (i+1) else 1
  have h := moved_indicator_expansion (s.characters hx l hc).𝔪 (G.analytic.space i) (G.analytic.space (i+1))
    (C.left_weight (o a.Q x) (R x ^ 8) (i+1) (card (G.analytic.Y i)))
    (C.left_weight (o a.Q x) (R x ^ 8) (i+1) (card (G.analytic.Y (i+1))))
    (G.liftFrequency i) (G.liftFrequency_spec i) (inclMatrix (s.characters hx l hc).𝔪.ResidueRing Sum.inl)
    (G.representatives u i) k'
  unfold classes
  rw [G.movedPoint_apply]
  have hk : (if i+1 ≤ G.analytic.len then (G.representatives u (i+1)).val else 1) = k'.val := by
    unfold k'
    split <;> rfl
  rw [hk]
  exact h

end Colmez.ChosenBottom.Stage.GradedRow
