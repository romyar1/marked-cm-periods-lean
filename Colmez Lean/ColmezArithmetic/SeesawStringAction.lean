import ColmezArithmetic.SeesawStringShift
import ColmezArithmetic.SeesawTripleFrame

/-!
# The triple action fixes the string translation

In rational coordinates the three groups act on the definite
summands and fix each string pointwise. This also applies to the
adjoint string in the space with negated form. The block calculation
adapts Axiom Math, New/UpperBound/Seesaw/EdgePairEvaluation.lean,
revision c578e9b1, Apache 2.0.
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

variable [Fintype Z] (g : G E (1 : X → ℤˣ)) (h : G E (1 : Y → ℤˣ))
    (k : G E (1 : Z → ℤˣ))

theorem string_fixed :
    W.ratCoordMatrix (B.inclX h) * A.stringMap B * V.ratCoordMatrix (A.inclX g)⁻¹ =
      A.stringMap B := by
  simp [← map_inv,stringMap,reindex_equiv A.indexEquiv,reindex_equiv B.indexEquiv,
    ratCoordMatrix_inclX,← Matrix.ext_iff,Matrix.mul_apply,Matrix.one_apply]

set_option maxHeartbeats 650000 in
theorem adjoint_string_fixed :
    V.ratCoordMatrix (A.inclX g) * V.formAdjoint W (A.stringMap B) *
      W.ratCoordMatrix (B.inclX h)⁻¹ = V.formAdjoint W (A.stringMap B) := by
  simp [← map_inv,A.formAdjoint_apply B,stringMap,stringReversal,reindex_equiv A.indexEquiv,
    reindex_equiv B.indexEquiv,ratCoordMatrix_inclX,← Matrix.ext_iff,Matrix.mul_apply,
    Matrix.one_apply]

variable [WeilData E]

theorem stringPair_fixed :
    (flipSum V U).ratCoordMatrix (G.sum ((A.inclX g).neg,C.inclX k)) * stringPair A B C *
      W.ratCoordMatrix (B.inclX h)⁻¹ = stringPair A B C := by
  have hsum : (flipSum V U).ratCoordMatrix (G.sum ((A.inclX g).neg,C.inclX k)) =
      fromBlocks (V.ratCoordMatrix (A.inclX g)) 0 0 (U.ratCoordMatrix (C.inclX k)) := by
    rw [← ratCoordMatrix_flipSpace (V := V) (A.inclX g)]
    simp [flipSum,ratCoordMatrix_eq,Space.sum,blockGL,fromBlocks_multiply]
  rw [hsum,stringPair,fromBlocks_mul_fromRows,fromRows_mul,Matrix.zero_mul,add_zero,
    Matrix.zero_mul,zero_add,adjoint_string_fixed,string_fixed]

theorem finCoord_action (f : G E ε) (x : I → 𝔸 E) :
    f.2 *ᵥ finCoord x = finCoord (f.adeleMatrix *ᵥ x) := by
  funext i
  simp [Matrix.mulVec,dotProduct,finCoord,Prod.snd_sum,Finset.mul_sum,mul_left_comm]

theorem stringShift_fixed :
    (G.onHom (B.inclX h,G.sum ((A.inclX g).neg,C.inclX k))).2 *ᵥ stringShift A B C =
      stringShift A B C := by
  rw [stringShift,finCoord_action]
  apply congrArg finCoord
  have he := congrArg (W.homAtPoint (flipSum V U)) (stringPair_fixed A B C g h k)
  simpa [homAtPoint,↓G.onHom_mulVec,Matrix.mul_assoc,ratCoordMatrix_eq] using he

end Colmez.Seesaw
