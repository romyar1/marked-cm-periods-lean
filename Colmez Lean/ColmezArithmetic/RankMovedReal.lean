import ColmezArithmetic.RankMiddleMean

/-!
# Separation of the real and finite translates

The real vector may depend on the two archimedean arguments. It is
the same for all finite arguments, including on the terminal edge
where the outgoing finite variable is the identity.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw New.Fock NumberField SharedLean.CM
open scoped Classical
namespace Colmez.RankFilling

theorem move_integrated {E I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ε : I → ℤˣ} {η : J → ℤˣ} (V : Space E I ε) (U : Space E J η)
    {𝔪 : Modulus E} {m : ℕ} (u : Auxiliary 𝔪 m) (o H j : ℕ)
    (ξ : GInf E ε) (ζ : GInf E η)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε η))))
    (F : (V.hom U).finitePart) :
    ∃ w : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns ε η))),
      ∀ (y : Gf E I) (z : Gf E J),
        twistedPairWeil (rankTwist (u.μ o H j)) ((ξ,y),ζ,z) ((V.hom U).integrated v F.val) =
          (V.hom U).integrated w (liftWeilFin (u.μ o H j) (y,z) F).val := by
  have := u.left_weight o H j (Fintype.card I)
  have := u.left_weight o H j (Fintype.card J)
  exact ⟨_, fun y z ↦ pairWeil_integrated_all
    (a := u.left o H j (Fintype.card I)) (b := u.left o H j (Fintype.card J))
    ξ y ζ z v F.val⟩

end Colmez.RankFilling
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)

theorem analytic_char (r : ℕ) :
    G.analytic.char r = rankTwist (pointChar (s := s) (hx := hx) (l := l) (hc := hc) r) := by
  change plusChar (s.rowAuxiliary hx l hc) (o a.Q x) (R x ^ 8) (0+r+1) = _
  rw [Nat.zero_add]
  rfl

set_option maxHeartbeats 1200000 in
theorem movedArrow_real (ξ : ∀ r, GInf s.L (G.analytic.signs r)) (r : ℕ)
    (ζ : GInf s.L (G.analytic.signs (r+1))) :
    ∃ v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns s.L
      (homSigns (G.analytic.signs r) (G.analytic.signs (r+1))))),
      ∀ y : ∀ i, Gf s.L (G.analytic.Y i),
        G.movedArrow ξ y r (ζ, if r+1 ≤ G.analytic.len then y (r+1) else 1) =
          ((G.analytic.space r).hom (G.analytic.space (r+1))).integrated v
            (G.movedPoint (rowClasses G.analytic G.levelsAt y) r).val := by
  obtain ⟨v,hv⟩ := move_integrated (G.analytic.space r) (G.analytic.space (r+1))
    (s.characters hx l hc).u (o a.Q x) (R x ^ 8) (r+1) (ξ r) ζ
    (polyVector (realSigns s.L (homSigns _ _))
      ((s.triangle G.Y).polyUp (o a.Q x) (R x ^ 8) 0 r)) (G.originalPoint r)
  refine ⟨v,fun y ↦ ?_⟩
  rw [G.movedPoint_apply,movedArrow,G.analytic_char]
  exact hv _ _

end Colmez.ChosenBottom.Stage.GradedRow
