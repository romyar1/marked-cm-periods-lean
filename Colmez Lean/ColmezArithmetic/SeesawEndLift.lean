import New.UpperBound.Seesaw.EdgePairEvaluation

/-!
# The last double lift in an arbitrary marked order

The marked target need not be a disjoint union by definition. We
transport the grade-zero basis along the endpoint equivalence, retaining
the original upper space and its action. This adapts Axiom Math,
New/UpperBound/Seesaw/EdgePairEvaluation.lean, lastDoubleLift,
revision c578e9b1, Apache 2.0.
-/
noncomputable section
open New New.Seesaw New.Space New.Exchange New.Grading Matrix Fintype Function
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E ι ι' ι'' X X' X'' X₀ : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p : E}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (Y'' : Grading V'' N X₀ s'')
  (e : X₀ ⊕ Unit ≃ X'')

set_option maxHeartbeats 2400000 in
def orderedLastLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hp : p * star p = N) (hs : s = 1) : DoubleLiftData X'' Empty Y Y' Y'' :=
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  let j := isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ Sum.inl ⊕ᵥ
    ((Sum.inr ∘ Y''.indexEquiv ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦
      Sum.inl (Y.indexEquiv (Sum.inr ⟨0, hs.ge⟩))) ∘ e.symm))
  { zeroPart :=
      { index := ⟨j, by simp [j, Injective, ↓reindex_equiv e]⟩
        mem_range_index := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        incl := of fun a b ↦ if a = j b then
          if b = Sum.inr (Sum.inr (e (Sum.inr ()))) then p⁻¹ else 1 else 0
        incl_eq_zero := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
            ↓reindex_equiv e, sub_eq_zero]
          grind
        gram_incl := by
          simp [j, Y.gram_eq, Y''.gram_eq, apply_ite star, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, ↓reindex_equiv e]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    embX := MonoidHom.comp (G.blockEmb (e := e) Sum.elim_one_one.symm)
      (MonoidHom.inl (G E (1 : X₀ → ℤˣ)) (G E (1 : Unit → ℤˣ)))
    det_embX := by simp [G.blockEmb, Subtype.ext_iff]
    intertwines := by
      simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Finset.univ_eq_empty,
        ratCoordMatrix_inclX, G.blockEmb, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply,
        ↓reindex_equiv e]
    gradeOne := .ofIsEmpty
    stackedStringMap_apply := by
      simp [j, ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', Finset.univ_eq_empty,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, gradedGram, stringReversal,
        ↓reindex_equiv e]
      grind }

theorem orderedLast_definite (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hp : p * star p = N) (hs : s = 1) :
    (orderedLastLift Y Y' Y'' e h_string h_card hp hs).zeroPart.incl.submatrix id Sum.inr =
      Matrix.of fun a b ↦ if a = Sum.elim (Sum.inl ∘ Y.indexEquiv ∘ Sum.inl)
        ((Sum.inr ∘ Y''.indexEquiv ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦
          Sum.inl (Y.indexEquiv (Sum.inr ⟨0, hs.ge⟩))) ∘ e.symm) b then
        if b = .inr (e (.inr ())) then p⁻¹ else 1 else 0 := by
  refine Matrix.ext fun a b ↦ ?_
  simp [orderedLastLift]

end Colmez.Seesaw
