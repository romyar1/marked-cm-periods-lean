import ColmezArithmetic.RankBesselMove

/-!
# A change of graded matrix coordinates

Equality of the rational matrices in the two graded bases implies
compatibility of the Bessel subgroups, their unipotent kernels, the
Levi projections and the generic character. The string lengths can
subsequently be identified by a numerical equality.
-/

noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Measure Matrix
open scoped Classical

namespace Colmez.RankChain
variable {E ι ι' X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
    {a : GInf E ε → ℂ} {a' : GInf E ε' → ℂ}
    {J : Subgroup (Gf E ι)} {J' : Subgroup (Gf E ι')}
    {N : E} {s : ℕ}
    {D : TestChange V V' a a' J J'} {Y : Grading V N X s} {Y' : Grading V' N X s}

structure GradedChange (D : TestChange V V' a a' J J') (Y : Grading V N X s)
    (Y' : Grading V' N X s) : Prop where
  surj : Function.Surjective D.map
  coord : ∀ (g : G E ε) (i j : X ⊕ Fin s),
    V'.ratCoordMatrix (D.map g) (Y'.indexEquiv i) (Y'.indexEquiv j) =
    V.ratCoordMatrix g (Y.indexEquiv i) (Y.indexEquiv j)
  generic : Y'.genericConst = Y.genericConst

namespace GradedChange
variable (C : GradedChange D Y Y')

include C

omit [Fintype X] in
theorem bessel (g : G E ε) : D.map g ∈ Y'.besselGroup ↔ g ∈ Y.besselGroup := by
  rw [mem_besselGroup, mem_besselGroup]
  constructor
  · intro h i j
    obtain ⟨k,rfl⟩ := Y.indexEquiv.surjective i
    obtain ⟨l,rfl⟩ := Y.indexEquiv.surjective j
    simpa only [gradeOf, C.coord, Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
      using h (Y'.indexEquiv k) (Y'.indexEquiv l)
  · intro h i j
    obtain ⟨k,rfl⟩ := Y'.indexEquiv.surjective i
    obtain ⟨l,rfl⟩ := Y'.indexEquiv.surjective j
    simpa only [gradeOf, C.coord, Equiv.symm_apply_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
      using h (Y.indexEquiv k) (Y.indexEquiv l)

omit [Fintype X] in
theorem unip {g : G E ε} (hg : g ∈ Y.unipotent) : D.map g ∈ Y'.unipotent := by
  refine Y'.mem_unipotent.mpr fun i j ↦ ?_
  obtain ⟨k,rfl⟩ := Y'.indexEquiv.surjective i
  obtain ⟨l,rfl⟩ := Y'.indexEquiv.surjective j
  simpa only [gradeOf, Matrix.sub_apply, C.coord, Equiv.symm_apply_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq] using Y.mem_unipotent.mp hg (Y.indexEquiv k) (Y.indexEquiv l)

theorem incl (b : G E (1 : X → ℤˣ)) : D.map (Y.inclX b) = Y'.inclX b := by
  apply V'.isEmbedding_ratCoordMatrix.injective
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨k,rfl⟩ := Y'.indexEquiv.surjective i
  obtain ⟨l,rfl⟩ := Y'.indexEquiv.surjective j
  rw [C.coord, Y.ratCoordMatrix_inclX, Y'.ratCoordMatrix_inclX]
  simp only [gradedBlocks, submatrix_apply, Equiv.symm_apply_apply]

def onBessel (C : GradedChange D Y Y') : Y.besselGroup →* Y'.besselGroup :=
  (D.map.comp Y.besselGroup.subtype).codRestrict _ fun r ↦ (C.bessel r.val).mpr r.prop

omit [Fintype X] in
theorem onto : Function.Surjective C.onBessel := by
  intro r
  obtain ⟨g,hg⟩ := C.surj r.val
  exact ⟨⟨g,(C.bessel g).mp (hg.symm ▸ r.prop)⟩,Subtype.ext hg⟩

theorem levi (r : Y.besselGroup) : Y'.leviPart (C.onBessel r) = Y.leviPart r := by
  have hu := C.unip (Y.mul_inv_inclX_leviPart_mem r)
  rw [map_mul, map_inv, C.incl] at hu
  have he : C.onBessel r = ⟨D.map r.val * (Y'.inclX (Y.leviPart r))⁻¹ * Y'.inclX (Y.leviPart r),
      mul_mem (Y'.unipotent_le_besselGroup hu) (Y'.inclX_mem_besselGroup _)⟩ :=
    Subtype.ext (mul_inv_cancel_right _ _).symm
  rw [he, Y'.leviPart_mul_inclX hu]

omit [Fintype X] in
theorem shift_entry (i j : X ⊕ Fin s) :
    Y'.shift (Y'.indexEquiv i) (Y'.indexEquiv j) = Y.shift (Y.indexEquiv i) (Y.indexEquiv j) := by
  simp only [shift, gradedBlocks, Matrix.map_apply, submatrix_apply, Equiv.symm_apply_apply, C.generic]

theorem trace (g : G E ε) :
    (Y'.shift * V'.ratCoordMatrix (D.map g)).trace = (Y.shift * V.ratCoordMatrix g).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Y'.indexEquiv.sum_comp, ← Y.indexEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Y'.indexEquiv.sum_comp, ← Y.indexEquiv.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [C.coord, C.shift_entry]

variable [WeilData E]

theorem character (g : G E ε) : Y'.unipotentChar (D.map g) = Y.unipotentChar g := by
  rw [unipotentChar, unipotentChar, C.trace]

def besselChange (C : GradedChange D Y Y') : BesselChange D Y Y' where
  map := C.onBessel
  onto := C.onto
  coe _ := rfl
  levi := C.levi
  character r := by
    rw [C.levi, ← C.incl, ← map_inv]
    exact (congrArg Y'.unipotentChar (map_mul D.map _ _).symm).trans (C.character _)

end GradedChange
end Colmez.RankChain
