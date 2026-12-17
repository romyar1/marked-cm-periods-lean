import ColmezArithmetic.RankCompactGrading
import Lib.Weil.Periods.ConstantTerm

/-!
# Independence of an unfolding step under reindexing the compact coordinates

Reindexing either definite block preserves the rational string map. For the source
we also transport the integrand across the identical Bessel subgroups.
-/
noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Matrix
open scoped Classical
namespace Colmez.RankFilling

variable {E ι ι' X T Y : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [DecidableEq X] [DecidableEq T] [DecidableEq Y]
    [Fintype X]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} {N : E}
    {n m : ℕ} (A : Grading V N T n) (f : X ⊕ Unit ≃ T) (B : Grading V' N Y m)

theorem marked_string_left : (markedGrade A f).stringMap B = A.stringMap B := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨j,rfl⟩ := A.indexEquiv.surjective j
  cases i <;> cases j <;> simp [stringMap, gradedBlocks, markedGrade]

theorem marked_string_right : B.stringMap (markedGrade A f) = B.stringMap A := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := A.indexEquiv.surjective i
  obtain ⟨j,rfl⟩ := B.indexEquiv.surjective j
  cases i <;> cases j <;> simp [stringMap, gradedBlocks, markedGrade]

variable [WeilData E] (α : (n : Type) → [Fintype n] → AutChar E)

theorem marked_step_left (Φ : 𝒮 (V.hom V')) (w : A.besselGroup → ℂ) (g : G E ε') :
    (markedGrade A f).unfoldStep B α Φ (fun r ↦ w (markedBessel A f r)) g =
      A.unfoldStep B α Φ w g := by
  rw [unfoldStep, unfoldStep,
    ← marked_integral A f (fun r ↦ w r * A.constTermAtStringMap B α Φ r g)]
  simp only [constTermAtStringMap, constTerm, mapDegree, marked_degree, marked_string_left]
  rfl

theorem marked_step_right (Φ : 𝒮 (V'.hom V)) (w : B.besselGroup → ℂ) (g : G E ε) :
    B.unfoldStep (markedGrade A f) α Φ w g = B.unfoldStep A α Φ w g := by
  simp only [unfoldStep, constTermAtStringMap, marked_degree, marked_string_right]

variable [Fintype T]

omit [WeilData E] in
theorem marked_adelic_incl (g : G E (1 : X ⊕ Unit → ℤˣ)) :
    (markedGrade A f).inclX g = A.inclX (G.reindex f (by rfl) g) := by
  apply V.isEmbedding_ratCoordMatrix.injective
  rw [ratCoordMatrix_inclX, ratCoordMatrix_inclX, G.adeleMatrix_reindex]
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i|i,rfl⟩ := A.indexEquiv.surjective i <;>
    obtain ⟨j|j,rfl⟩ := A.indexEquiv.surjective j <;>
    simp [gradedBlocks,markedGrade]

theorem marked_source_incl {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (t : (WeylIndex T κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm T κ e)
    (g : G E (1 : X ⊕ Unit → ℤˣ)) :
    A.sourceFn t φ (markedBessel A f ⟨(markedGrade A f).inclX g,
      (markedGrade A f).inclX_mem_besselGroup g⟩) =
      algFormCoeff 1 t φ (G.reindex f (by rfl) g) := by
  rw [← A.sourceFn_inclX]
  apply congrArg (A.sourceFn t φ)
  exact Subtype.ext (marked_adelic_incl A f g)

end Colmez.RankFilling
