import ColmezArithmetic.FixedTranslate
import Colmez.ThinUltra

/-!
# Separation by the square root of the discriminant

Subtract two columns in the embedding matrix of an integral basis.
One of the differences has norm at least that of the determinant.
This works at ramified as well as unramified primes.
-/

noncomputable section
namespace Colmez.Local.Fixed

open New NumberField Finset Matrix Module Module.Free
open scoped Classical

theorem det_separation {I K : Type} [Fintype I] [DecidableEq I] [NormedField K]
    [IsUltrametricDist K] (M : Matrix I I K) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (i j : I) (hij : i ≠ j) : ∃ k, ‖M.det‖ ≤ ‖M k i - M k j‖ := by
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun k => ‖M k i - M k j‖) ⟨i,mem_univ i⟩
  let A := M.updateCol i (fun r => M r i - M r j)
  have hA : A.det = M.det := by
    simpa [A, sub_eq_add_neg] using M.det_updateCol_add_smul_self hij (-1)
  have hcol : ∀ r c, ‖A r c‖ ≤ if c = i then ‖M k i - M k j‖ else 1 := by
    intro r c
    split
    · rename_i h; subst c
      rw [show A r i = M r i - M r j from Matrix.updateCol_self]
      exact hk r (mem_univ r)
    · rename_i h
      rw [show A r c = M r c from Matrix.updateCol_ne h]
      exact hM r c
  refine ⟨k, ?_⟩
  rw [← hA]
  simpa using ultra_norm_det_le A _ (fun c => by split <;> positivity) hcol

variable {R : Type} [Field R] [NumberField R] {p : ℕ} [Fact p.Prime]

/-- A real integer separating any two p-adic embeddings. The lemma
holds for arbitrary number fields and needs no local splitting. -/
theorem discr_separation (f g : R →ₐ[ℚ] ℂ_[p]) (hfg : f ≠ g) :
    ∃ z : 𝓞 R, Real.sqrt ‖(NumberField.discr R : ℂ_[p])‖ ≤ ‖f z - g z‖ := by
  let e : ChooseBasisIndex ℤ (𝓞 R) ≃ (R →ₐ[ℚ] ℂ_[p]) :=
    Fintype.equivOfCardEq (by rw [AlgHom.card, ← finrank_eq_card_chooseBasisIndex,
      RingOfIntegers.rank])
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ_[p] (integralBasis R) e
  have hd : (NumberField.discr R : ℂ_[p]) = M.det ^ 2 := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ_[p] (integralBasis R) e
    rw [← NumberField.coe_discr, map_intCast] at h
    exact h
  have hM : ∀ i j, ‖M i j‖ ≤ 1 := by
    intro i j
    change ‖e j (integralBasis R i)‖ ≤ 1
    rw [integralBasis_apply]
    exact norm_le_one_of_isIntegral (e j).toRingHom (RingOfIntegers.basis R i).property
  obtain ⟨k,hk⟩ := det_separation M hM _ _ (e.symm.injective.ne hfg)
  change ‖M.det‖ ≤ ‖e (e.symm f) (integralBasis R k) - e (e.symm g) (integralBasis R k)‖ at hk
  rw [e.apply_symm_apply, e.apply_symm_apply, integralBasis_apply] at hk
  refine ⟨RingOfIntegers.basis R k, ?_⟩
  rw [hd, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  exact hk

end Colmez.Local.Fixed
