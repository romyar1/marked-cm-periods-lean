import ColmezArithmetic.RankCompactGrading
import ColmezArithmetic.SeesawTriple

/-!
# The actual finite string translation

The graded string maps vanish on the definite block of the middle
space. Consequently every lift factored over its definite rows has
adjoint killing the translation. The row and adjoint calculations
adapt Axiom Math, New/UpperBound/Seesaw/AdmissibleEvaluation.lean
and EdgePairEvaluation.lean, revision c578e9b1, Apache 2.0.
-/
noncomputable section
open New New.Space New.Grading New.Seesaw New.WeilData New.Weil NumberField Matrix
open scoped Classical Kronecker
namespace Colmez.Seesaw

variable {E I J K X Y Z : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : K → ℤˣ} {V : Space E I ε} {W : Space E J η}
    {U : Space E K ζ} {N : E} {p q r : ℕ}
    (A : Grading V N X p) (B : Grading W N Y q) (C : Grading U N Z r)

def compactRows : Matrix Y J (𝔸f E) :=
  (inclMatrix (𝔸f E) (B.indexEquiv ∘ Sum.inl))ᵀ * W.xFin.val

theorem compactRows_adjoint :
    (compactRows B)ᴴ = W.xFin⁻¹.val * inclMatrix (𝔸f E) (B.indexEquiv ∘ Sum.inl) := by
  simp [compactRows,inv_eq_left_inv W.gram_xFin,← Matrix.ext_iff,Matrix.mul_apply,
    B.gram_eq,gradedGram,inclMatrix,Matrix.one_apply,reindex_equiv B.indexEquiv]

def stringPair : Matrix (I ⊕ K) J (𝔸 E) :=
  fromRows (V.formAdjoint W (A.stringMap B)) (B.stringMap C)

theorem stringPair_vanish :
    (stringPair A B C).map Prod.snd * inclMatrix (𝔸f E) (B.indexEquiv ∘ Sum.inl) = 0 := by
  simp [mul_inclMatrix,← Matrix.ext_iff,stringPair,A.formAdjoint_apply B,stringMap,stringReversal,
    reindex_equiv A.indexEquiv,reindex_equiv C.indexEquiv]

variable [WeilData E]

def stringShift : (I ⊕ K) × J → 𝔸f E :=
  finCoord (W.homAtPoint (flipSum V U) (stringPair A B C))

theorem stringShift_orthogonal {P : Type} (T : Matrix (I ⊕ K) P (𝔸f E)) :
    (T ⊗ₖ (compactRows B)ᵀ)ᴴ *ᵥ stringShift A B C = 0 := by
  have h : (T ⊗ₖ (compactRows B)ᵀ)ᴴ = Tᴴ ⊗ₖ ((compactRows B)ᴴ)ᵀ :=
    conjTranspose_kronecker _ _
  rw [h,stringShift,finCoord_homAtPoint,kronecker_mulVec_eq_matrixToVec,vecToMatrix_matrixToVec]
  simp [Matrix.mul_assoc,compactRows_adjoint,stringPair_vanish]

end Colmez.Seesaw
