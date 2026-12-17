import ColmezArithmetic.RankCayley
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors

/-!
# Relabelling the signed real unitary group and its maximal compact

At the real place we use the Cayley volume, and on the maximal compact
we use its Haar probability measure.
-/

noncomputable section
open New MeasureTheory Measure Matrix
open scoped Classical

namespace Colmez.RankChain.Relabel

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (ε : ι → ℤˣ)

omit [Fintype ι] [Fintype ι'] in
theorem sign : (signMatrix ε).submatrix e.symm e.symm = signMatrix (ε ∘ e.symm) := by
  simp [signMatrix]

abbrev unitary : USign ε ≃* USign (ε ∘ e.symm) := U.reindex e (sign e ε)

theorem compact_iff (g : USign ε) : unitary e ε g ∈ maxCompactU (ε ∘ e.symm) ↔
    g ∈ maxCompactU ε := by
  change reindexGL e g.val ∈ U (1 : Matrix ι' ι' ℂ) ↔ g.val ∈ U 1
  rw [mem_U, mem_U]
  simp [← Matrix.ext_iff, Matrix.one_apply]
  constructor
  · intro h i j
    simpa using h (e i) (e j)
  · intro h i j
    simpa using h (e.symm i) (e.symm j)

def compact : maxCompactU ε ≃* maxCompactU (ε ∘ e.symm) where
  toEquiv := (unitary e ε).subtypeEquiv fun g ↦ (compact_iff e ε g).symm
  map_mul' x y := Subtype.ext (map_mul (unitary e ε) x.val y.val)

theorem compact_apply (g : maxCompactU ε) :
    ((compact e ε g).val : Matrix ι' ι' ℂ) =
      (g.val : Matrix ι ι ℂ).submatrix e.symm e.symm := rfl

theorem compact_haar :
    MeasurePreserving (compact e ε) (haarK ε) (haarK (ε ∘ e.symm)) := by
  apply MonoidHom.measurePreserving (f := (compact e ε).toMonoidHom) _ (compact e ε).surjective
    (by simp)
  exact ((continuous e (sign e ε)).comp continuous_subtype_val).subtype_mk _

end Colmez.RankChain.Relabel
