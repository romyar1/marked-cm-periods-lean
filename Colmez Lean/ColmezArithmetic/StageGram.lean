import ColmezArithmetic.StageDiagram
import ColmezArithmetic.SeparationExitAverage

/-!
# The integral tensor embedding and its Gram matrix

Work over the normal field of definition of the model. Every complex
embedding gives the same integral Gram form. Complex conjugation at
the distinguished embedding defines the involution on the columns.
-/
noncomputable section
open NumberField SharedLean.CM Finset Matrix
open scoped Classical ComplexOrder Matrix
namespace Colmez
variable {L J I : Type} [Field L] [NumberField L] [Fintype I] [Fintype J]

section Involution
variable [IsGalois ℚ L]

def conjugateAt (σ : L →+* ℂ) : L →+* L :=
  ((embeddingEquiv L σ.toRatAlgHom).symm (bar L σ.toRatAlgHom)).toRingHom

theorem conjugateAt_spec (σ : L →+* ℂ) (y : L) :
    σ (conjugateAt σ y) = star (σ y) :=
  AlgHom.congr_fun ((embeddingEquiv L σ.toRatAlgHom).apply_symm_apply (bar L σ.toRatAlgHom)) y

theorem conjugateAt_involutive (σ : L →+* ℂ) : Function.Involutive (conjugateAt σ) := by
  intro y
  apply σ.injective
  rw [conjugateAt_spec, conjugateAt_spec, star_star]

end Involution

def tensorGram (L : Type) [Field L] (T : Matrix I J ℤ) : Matrix J J L :=
  (Tᵀ * T).map (Int.cast : ℤ → L)

omit [NumberField L] [Fintype J] in
theorem tensorGram_map (T : Matrix I J ℤ) (σ : L →+* ℂ) :
    (tensorGram L T).map σ = (T.map (Int.cast : ℤ → ℂ))ᴴ * T.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [tensorGram, Matrix.mul_apply, Int.cast_sum]

omit [NumberField L] in
theorem tensorGram_pos {T : Matrix I J ℤ}
    (ht : Function.Injective (T.map (Int.cast : ℤ → ℂ)).mulVec) (σ : L →+* ℂ) :
    ((tensorGram L T).map σ).PosDef := by
  rw [tensorGram_map]
  exact PosDef.conjTranspose_mul_self _ ht

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

omit [NumberField L] [Fintype J] in
theorem tensorGram_integral (T : Matrix I J ℤ) (p : Nat.Primes)
    (ι : L →+* PadicAlgCl p.val) (i j : J) : ‖ι (tensorGram L T i j)‖ ≤ 1 := by
  rw [tensorGram, Matrix.map_apply, map_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ _

end Colmez
