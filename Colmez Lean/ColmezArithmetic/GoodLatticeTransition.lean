import ColmezArithmetic.GoodCoordinateLattice
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integral split changes of tangent coordinates
-/

noncomputable section
namespace Colmez.Local.Good

open New Matrix
open scoped Classical Matrix

variable {U T M : Type} [Fintype U] [Fintype T] {p : ℕ} [Fact p.Prime]

omit [Fintype T] in
theorem integral_mulVec (A : Matrix T U (valRingCp p)) (v : U → ℂ_[p])
    (hv : ∀ i, ‖v i‖ ≤ 1) (t : T) :
    ‖(A.map (valRingCp p).subtype *ᵥ v) t‖ ≤ 1 := by
  apply mem_valRingCp.mp
  apply (valRingCp p).sum_mem
  intro i _
  exact (valRingCp p).mul_mem (A t i).prop (mem_valRingCp.mpr (hv i))

theorem CoordinateLattice.transition [DecidableEq T] {v : M → U → ℂ_[p]}
    (h : CoordinateLattice v) (A : Matrix T U (valRingCp p)) (B : Matrix U T (valRingCp p))
    (he : A.map (valRingCp p).subtype * B.map (valRingCp p).subtype = 1) :
    CoordinateLattice (fun m => A.map (valRingCp p).subtype *ᵥ v m) := by
  let f := (A.map (valRingCp p).subtype).mulVecLin.restrictScalars (valRingCp p)
  intro y
  change y ∈ Submodule.span (valRingCp p) (Set.range (f ∘ v)) ↔ _
  rw [Set.range_comp,← Submodule.map_span]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact integral_mulVec A x ((h x).mp hx)
  intro hy
  refine ⟨B.map (valRingCp p).subtype *ᵥ y,(h _).mpr (integral_mulVec B y hy),?_⟩
  change A.map (valRingCp p).subtype *ᵥ (B.map (valRingCp p).subtype *ᵥ y) = y
  rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]

end Colmez.Local.Good
