import ColmezArithmetic.AbelianTheta
import ColmezArithmetic.SeparationRayField

/-!
# Oddness and the kernel field

The element conjugating any complex embedding acts nontrivially on
the kernel field. In particular each infinite place of that field
ramifies over the real base.
-/
noncomputable section
open NumberField IntermediateField
open scoped Classical
namespace Colmez.Ray
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

theorem place_over (v : InfinitePlace F) :
    ∃ w : InfinitePlace K, w.LiesOver v := by
  let := v.embedding.toAlgebra
  let τ : K →ₐ[F] ℂ := IsAlgClosed.lift
  have he : ComplexEmbedding.LiesOver τ.toRingHom v.embedding := ⟨RingHom.ext τ.commutes⟩
  exact ⟨InfinitePlace.mk τ.toRingHom,
    ⟨v.mk_embedding ▸ AbsoluteValue.LiesOver.under_eq (InfinitePlace.mk τ.toRingHom).1
      (InfinitePlace.mk v.embedding).1⟩⟩

variable [IsGalois F K] {χ : (K ≃ₐ[F] K) →* ℂ}

theorem odd_descended (h : TotallyOddLine χ) : TotallyOddLine (descended χ) := by
  intro φ
  let M := fixedField χ.ker
  let := φ.toAlgebra
  let τ : K →ₐ[M] ℂ := IsAlgClosed.lift
  obtain ⟨g,hg,hχ⟩ := h τ.toRingHom
  refine ⟨AlgEquiv.restrictNormalHom M g,fun z => ?_,(descended_restrict χ g).trans hχ⟩
  have HT (z : M) : τ (z : K) = φ z := τ.commutes z
  rw [← HT,← HT,AlgEquiv.restrictNormalHom_apply]
  exact hg _

omit [NumberField F] [NumberField K] [IsGalois F K] in
theorem odd_ramified (h : TotallyOddLine χ) (w : InfinitePlace K) :
    w.IsRamified F ∧ ∀ σ : K ≃ₐ[F] K, ComplexEmbedding.IsConj w.embedding σ → χ σ = -1 := by
  obtain ⟨g,hg,hχ⟩ := h w.embedding
  have hc : ComplexEmbedding.IsConj w.embedding g := RingHom.ext (fun z => (hg z).symm)
  refine ⟨?_,fun σ hσ => (congrArg χ (hσ.ext hc)).trans hχ⟩
  change ¬ w.IsUnramified F
  rw [← w.mk_embedding,hc.isUnramified_mk_iff]
  intro he
  rw [he,map_one] at hχ
  norm_num at hχ

end Colmez.Ray
