import ColmezArithmetic.SeesawDisplacement
import ColmezArithmetic.SeesawLattices
import Lib.Weil.Periods.PointLattice

/-!
# Local frequency on a lower row

We extract the grade minus one part of the displacement at graded
representatives of the two Bessel orbits. It sends the projection of
the first lattice to the intersection of the second lattice with its
string. This proves the frequency input to the support induction from
the Heisenberg periods of the finite data. The graded argument is based
on Axiom Math's `New.UpperBound.Seesaw.Frequency`.
-/

noncomputable section

open New New.Space New.Grading New.WeilData Matrix
open scoped Pointwise

namespace Colmez.Seesaw

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {V : Space E ι ε} {V' : Space E ι' ε'}
    {X X' : Type} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
    {s : ℕ} {N : E} {Y : Grading V N X s} {Y' : Grading V' N X' (s-1)}

omit [Fintype X] [Fintype X'] in
/-- Extract a fixed homogeneous component by summing over the *target*
grades. Each summand is a composition of two projections and the map. -/
theorem component_preserves_lattices {L : Submodule (Ô E) (ι → 𝔸f E)}
    {L' : Submodule (Ô E) (ι' → 𝔸f E)} (hL : Y.IsGraded L) (hL' : Y'.IsGraded L')
    {W T : Matrix ι' ι (𝔸f E)} (hW : ∀ u ∈ L, W *ᵥ u ∈ L') (d : ℤ)
    (hT : ∀ i j, T i j = if Y.gradeOf j = Y'.gradeOf i - d then W i j else 0)
    {u : ι → 𝔸f E} (hu : u ∈ L) : T *ᵥ u ∈ L' := by
  let S := Finset.univ.image Y'.gradeOf
  have he : T *ᵥ u = ∑ a ∈ S, Y'.gradeProj a (W *ᵥ Y.gradeProj (a-d) u) := by
    simp only [gradeProj, mulVecLin_apply, mulVec_mulVec, ← Matrix.sum_mulVec]
    apply congrArg (fun B : Matrix ι' ι (𝔸f E) ↦ B *ᵥ u)
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (Y'.gradeOf i)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    · simp [hT]
    · intro a _ ha
      simp [Ne.symm ha]
  rw [he]
  exact L'.sum_mem fun a _ ↦ hL' a _ (hW _ (hL (a-d) _ hu))

omit [Fintype X'] in
/-- A finite Bessel element has no strictly negative degree entries. -/
theorem bessel_matrix_degree {r : Gf E ι} (hr : r ∈ Y.besselFin) :
    HasDegreeGe Y.gradeOf Y.gradeOf 0 (V.ratCoordMatrixFin r) := by
  intro i j h
  have hg : (1, r) ∈ Y.besselGroup := hr
  simpa [ratCoordMatrix_inr] using
    congrArg Prod.snd (Y.hasDegreeGe_zero_of_mem_besselGroup hg i j h)

/-- Transport a congruence modulo nonnegative degree to arbitrary Bessel
representatives. The shift is fixed modulo that same filtration. -/
theorem translate_displacement {r : Gf E ι} (hr : r ∈ Y.besselFin)
    {t : Gf E ι'} (ht : t ∈ Y'.besselFin) {c : 𝔸f E} {W : Matrix ι' ι (𝔸f E)}
    (hW : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (W - c • (Y.stringMap Y').map Prod.snd)) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0
      (V'.ratCoordMatrixFin t * (W * V.ratCoordMatrixFin r) -
        c • (Y.stringMap Y').map Prod.snd) := by
  let A := V.ratCoordMatrixFin r
  let B := V'.ratCoordMatrixFin t
  let S := (Y.stringMap Y').map Prod.snd
  have herr : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (B * ((W - c • S) * A)) :=
    (bessel_matrix_degree ht).mul (hW.mul (bessel_matrix_degree hr) (zero_add 0).ge) (zero_add 0).ge
  intro i j hij
  have hsub : (B * (S * A) - S) i j = 0 := by
    simpa [B, S, A, ratCoordMatrix_inr, Matrix.mul_apply, Prod.snd_sum] using
      congrArg Prod.snd (Y.hasDegreeGe_zero_mul_stringMap_mul_sub hr ht i j hij)
  have he : B * (W * A) - c • S = B * ((W - c • S) * A) + c • (B * (S * A) - S) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
  change (B * (W * A) - c • S) i j = 0
  rw [he, Matrix.add_apply, herr i j hij, Matrix.smul_apply, hsub, smul_zero, add_zero]

omit [Fintype X] [Fintype X'] in
theorem shift_off_degree (i : ι') (j : ι) (h : Y.gradeOf j ≠ Y'.gradeOf i - (-1)) :
    Y.stringMap Y' i j = 0 := by
  obtain ⟨i' | i', rfl⟩ := Y'.indexEquiv.surjective i <;>
    obtain ⟨j' | j', rfl⟩ := Y.indexEquiv.surjective j <;> simp [stringMap]
  have hne : i'.val ≠ j'.val := by
    simp only [gradeOf, Equiv.symm_apply_apply, Sum.elim_inr] at h
    omega
  simp [hne]

/-- On graded representatives, the finite shift is the entire
degree minus one component of the integral displacement. -/
theorem projected_shift {x : Gf E ι} {x' : Gf E ι'} {r : Gf E ι} {t : Gf E ι'}
    (hr : r ∈ Y.besselFin) (hgr : Y.IsGraded (V.lattice (r*x)))
    (ht : t ∈ Y'.besselFin) (hgt : Y'.IsGraded (V'.lattice (t*x')))
    {c : 𝔸f E} {W : Matrix ι' ι (𝔸f E)}
    (hm : ∀ u ∈ V.lattice x, W *ᵥ u ∈ V'.lattice x')
    (hW : HasDegreeGe Y'.gradeOf Y.gradeOf 0 (W - c • (Y.stringMap Y').map Prod.snd)) :
    c • (Y.latticePlus (r*x)).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤
      Y'.latticeMinus (t*x') := by
  let A := V'.ratCoordMatrixFin t * (W * V.ratCoordMatrixFin r⁻¹)
  have hA (u) (hu : u ∈ V.lattice (r*x)) : A *ᵥ u ∈ V'.lattice (t*x') := by
    rw [← mulVec_mem_lattice_mul (g := r⁻¹), inv_mul_cancel_left] at hu
    unfold A
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mem_lattice_mul]
    exact hm _ hu
  have hD := translate_displacement (inv_mem hr) ht hW
  have hcomp (i : ι') (j : ι) : (c • (Y.stringMap Y').map Prod.snd) i j =
      if Y.gradeOf j = Y'.gradeOf i - (-1) then A i j else 0 := by
    split_ifs with h
    · exact (sub_eq_zero.mp (hD i j (by omega))).symm
    · simp [shift_off_degree i j h]
  apply smul_le_iff_forall.mpr
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, hu, rfl⟩ := mem_latticePlus.mp hv
  have hmem := component_preserves_lattices hgr hgt hA (-1) hcomp hu
  have hsource : Y.stringMapFin Y' (Y.stringProj u) = Y.stringMapFin Y' u := by
    funext i
    obtain ⟨i | i, rfl⟩ := Y'.indexEquiv.surjective i <;>
      simp [stringMapFin, mulVec, dotProduct, reindex_equiv Y.indexEquiv, stringMap,
        stringProj_apply_inr]
  change c • Y.stringMapFin Y' (Y.stringProj u) ∈ Y'.latticeMinus (t*x')
  rw [hsource, mem_latticeMinus]
  refine ⟨by simpa [stringMapFin, smul_mulVec] using hmem, ?_⟩
  rw [stringProj_eq_self_iff]
  intro i
  simp [stringMapFin, mulVec, dotProduct, stringMap, reindex_equiv Y.indexEquiv]

variable [WeilData E] (R : AnalyticRow E)

/-- A common finite Heisenberg period and a pure tensor presentation
of each datum imply every frequency inclusion required in the support
argument. The real vector can vary from arrow to arrow. -/
theorem frequency_of_periods {a b : (𝔸f E)ˣ} (hab : a⁻¹ = star b / α)
    (hd : ∀ k, k+1 ≤ R.len → ∃ v f, R.datum k = ((R.space k).hom (R.space (k+1))).integrated v f ∧
      ∀ u ∈ stdLattice E (R.Y (k+1) × R.Y k),
        ((R.space k).hom (R.space (k+1))).finHeisenbergOp (b.val • u) f = f) :
    R.FrequencyBound a := by
  intro k hk g h Y₀ Y₁ hne r hr hgr t ht hgt
  obtain ⟨v, f, he, hf⟩ := hd k hk
  rw [he] at hne
  obtain ⟨W, hm, hw⟩ := string_displacement hne b hf
  rw [hab]
  exact projected_shift hr hgr ht hgt hm hw

end Colmez.Seesaw
