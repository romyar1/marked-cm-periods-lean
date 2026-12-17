import ColmezArithmetic.RankLastCoefficient
import ColmezArithmetic.RankMovedReal

/-!
# Reduction of both propagation laws to the two-step integral

The same identity is used with the identity embedding for an interior
pair and the marked extra-coordinate embedding for the last one.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw NumberField SharedLean.CM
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
    (σ₀ : B.L →+* ℂ) (d : G.Tuples → ∀ j, s.PairData j)
    (i : Fin (m x/2))

local notation "A₀" => G.firstGrade i
local notation "B₁" => G.middleGrade i
local notation "r₀" => 2*i.val
local notation "r₁" => 2*i.val+1
local notation "r₂" => 2*i.val+2

def IsPairIntegral {Z : Type} [Fintype Z] [DecidableEq Z]
    (C : Grading (G.analytic.space (r₂)) (l.N : s.L) Z (m x-1-(r₂)))
    (emb : New.G s.L (1 : Z → ℤˣ) → New.G s.L (1 : Rows x (r₂) → ℤˣ)) : Prop :=
  ∀ (ξ : ∀ r, GInf s.L (G.analytic.signs r)) (ζ : GInf s.L (G.analytic.signs (r₂)))
      (t : (s.Input hx (r₀) → ℂ) →ₗ[ℂ] ℂ),
    ∃ t' : (s.Input hx (r₂) → ℂ) →ₗ[ℂ] ℂ,
      ∀ (y : ∀ r, Gf s.L (G.analytic.Y r)) (φ : s.UpperAt hx i.val)
        (k : New.G s.L (1 : Z → ℤˣ)),
        doubleMean A₀ B₁ C (G.analytic.char (r₀)) (G.analytic.char (r₁))
          (G.movedArrow ξ y (r₀) (ξ (r₁),y (r₁)))
          (G.movedArrow ξ y (r₁) (ζ, if r₂ ≤ G.analytic.len then y (r₂) else 1))
          ((A₀).sourceFn t φ) (C.inclX k) =
        algFormCoeff 1 t' (G.pairStep M B g σ₀ d i.val y φ) (emb k)

set_option maxHeartbeats 1300000 in
theorem middle_of_integrals
    (hm : ∀ (i : Fin (m x/2)) (h : 2*i.val+2 ≤ m x - 1),
      G.IsPairIntegral M B g σ₀ d i (G.atGrade (2*i.val+2) h) id) :
    G.Middle M B g σ₀ d := by
  intro n hn ξ t
  have hlen := G.length_eq
  let i : Fin (m x/2) := ⟨n,by omega⟩
  obtain ⟨t',ht⟩ := hm i hn ξ (ξ (2*n+2)) t
  refine ⟨t',fun y φ k ↦ ?_⟩
  refine (G.middle_mean i ξ y t φ hn k).trans ?_
  have e := ht y φ (New.G.reindex (s.rowCompact hx (2*n+2)) (by rfl) k)
  rw [ite_eq_left (show 2*i.val+2 ≤ G.analytic.len from hn)] at e
  refine e.trans ?_
  exact (marked_source_incl (G.atGrade (2*n+2) hn) (s.rowCompact hx (2*n+2)) t'
    (G.pairStep M B g σ₀ d n y φ) k).symm

set_option maxHeartbeats 1600000 in
theorem last_of_integrals
    (hl : ∀ (i : Fin (m x/2)) (h : ¬ 2*i.val+2 ≤ m x - 1),
      G.IsPairIntegral M B g σ₀ d i (G.endGrade i h) (fun k ↦
        New.G.blockEmb (e := pairEndOrder s hx (2*i.val+2) (by omega))
          Sum.elim_one_one.symm (k,1))) :
    G.Last M B g σ₀ d := by
  intro ξ t
  have hlen := G.length_eq
  have hlast := G.last_pair_eq
  let i : Fin (m x/2) := ⟨G.lastPair,by omega⟩
  have h : ¬ 2*i.val+2 ≤ m x - 1 := by dsimp [i]; omega
  obtain ⟨t',ht⟩ := hl i h ξ 1 t
  refine ⟨covectorAt s hx _ G.pair_length t',fun y φ k ↦ ?_⟩
  refine (G.last_mean ξ y k i t φ hlast).trans ?_
  have e := ht y φ (G.lastPoint k (2*i.val+2) (by dsimp [i]; omega))
  rw [ite_eq_right (show ¬ 2*i.val+2 ≤ G.analytic.len from h)] at e
  exact e.trans (G.last_coefficient k t' (G.pairStep M B g σ₀ d i.val y φ))

end Colmez.ChosenBottom.Stage.GradedRow
