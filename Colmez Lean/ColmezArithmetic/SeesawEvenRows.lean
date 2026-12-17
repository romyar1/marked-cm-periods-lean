import ColmezArithmetic.SeesawStringShift

/-!
# Integral rows of the middle definite part

The even string does not meet the definite block in the graded
lattice. We read off the indicated rows of the integral change of
basis and then return to the original row order.
-/
noncomputable section
open New New.Space New.Grading NumberField Matrix New.Exchange
open scoped Classical Kronecker
namespace Colmez.Seesaw
open RankFilling

variable {E J Y T : Type} [Field E] [CMType E]
    [Fintype J] [DecidableEq J] [DecidableEq Y] [DecidableEq T] [Fintype T]
    {η : J → ℤˣ} {W : Space E J η} {N : E} {q : ℕ} (B : Grading W N Y q) (f : T ⊕ Unit ≃ Y)

theorem compactRows_marked (j : T ⊕ Unit) (i : J) :
    compactRows (markedGrade B f) j i = compactRows B (f j) i := by
  simp [compactRows,markedGrade,Matrix.mul_apply,inclMatrix,Matrix.one_apply]

theorem compactRows_integral {a π d : (𝔸f E)ˣ} {u : unitary (𝔸f E)}
    (hL : (markedGrade B f).SpansLattice a π u d) (he : ¬Odd q) :
    IsIntMatrix (Ô E) (compactRows B) := by
  obtain ⟨k,hk,h⟩ := hL
  let D := markedGrade B f
  intro l j
  obtain ⟨l,rfl⟩ := f.surjective l
  rw [← compactRows_marked]
  have hr : compactRows D l j = k.val (D.indexEquiv (Sum.inl l)) j := by
    change W.xFin.val = gradedLatticeBasis D.indexEquiv a π u d * k.val at h
    cases l <;> simp [compactRows,h,gradedLatticeBasis,Matrix.mul_apply,inclMatrix,Matrix.one_apply,
      reindex_equiv D.indexEquiv,he]
  exact hr.symm ▸ (mem_intGL.mp hk).1 _ _

theorem compactRows_lift {I P : Type} {A : Matrix I P (𝔸f E)} (hA : IsIntMatrix (Ô E) A)
    (hB : IsIntMatrix (Ô E) (compactRows B)) :
    IsIntMatrix (Ô E) (A ⊗ₖ (compactRows B)ᵀ) :=
  fun i j ↦ mul_mem (hA i.1 j.1) (hB j.2 i.2)

end Colmez.Seesaw
