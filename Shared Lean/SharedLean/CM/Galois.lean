import SharedLean.CM.Types
import Mathlib.NumberTheory.NumberField.CMField

/-! Complex conjugation on the automorphism group of a CM number field,
and the correspondence between geometric and group-theoretic CM types. -/

noncomputable section
open NumberField IsCMField
open scoped Classical ComplexConjugate

namespace SharedLean.CM
variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- Complex conjugation remains central after restricting scalars to ℚ. -/
def conjugation : Conjugation (K ≃ₐ[ℚ] K) where
  val := (complexConj K).restrictScalars ℚ
  sq := AlgEquiv.ext fun x => complexConj_apply_apply K x
  nontrivial := by
    intro h
    exact complexConj_ne_one K (AlgEquiv.ext fun x => AlgEquiv.ext_iff.mp h x)
  central := by
    intro g
    let τ : K →+* ℂ := Classical.choice inferInstance
    apply AlgEquiv.ext
    intro x
    apply τ.injective
    exact (complexEmbedding_complexConj K (τ.comp g.toRingEquiv.toRingHom) x).trans
      (complexEmbedding_complexConj K τ (g x)).symm

/-- Complex conjugation of embeddings with the domain fixed. -/
def bar (τ : K →ₐ[ℚ] ℂ) : K →ₐ[ℚ] ℂ :=
  (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp τ

omit [IsCMField K] in
@[simp] theorem bar_apply (τ : K →ₐ[ℚ] ℂ) (x : K) : bar K τ x = conj (τ x) := rfl

/-- A CM type expressed using all embeddings of the field. -/
abbrev EmbeddingType :=
  {S : Set (K →ₐ[ℚ] ℂ) // ∀ τ, bar K τ ∈ S ↔ τ ∉ S}

variable [IsGalois ℚ K] (τ : K →ₐ[ℚ] ℂ)

/-- Fixing the mark identifies the Galois group with the complex embeddings. -/
def embeddingEquiv : (K ≃ₐ[ℚ] K) ≃ (K →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (fun σ => τ.comp σ.toAlgHom) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun σ σ' h => AlgEquiv.ext fun x => τ.injective (AlgHom.congr_fun h x), ?_⟩
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, AlgHom.card])

omit [IsCMField K] in
@[simp] theorem embeddingEquiv_one : embeddingEquiv K τ 1 = τ := rfl

theorem embeddingEquiv_bar (σ : K ≃ₐ[ℚ] K) :
    embeddingEquiv K τ ((conjugation K).val * σ) = bar K (embeddingEquiv K τ σ) :=
  AlgHom.ext fun x => complexEmbedding_complexConj K τ.toRingHom (σ x)

/-- Relabeling through a fixed mark gives a bijection of *all* CM types. -/
def typeEquiv : EmbeddingType K ≃ (conjugation K).CMType where
  toFun S := ⟨(embeddingEquiv K τ) ⁻¹' S.val, fun σ => by
    simp only [Set.mem_preimage, embeddingEquiv_bar, S.property]⟩
  invFun T := ⟨(embeddingEquiv K τ).symm ⁻¹' T.val, fun ρ => by
    obtain ⟨σ, rfl⟩ := (embeddingEquiv K τ).surjective ρ
    simp only [Set.mem_preimage, ← embeddingEquiv_bar, Equiv.symm_apply_apply, T.property]⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext x; simp)

@[simp] theorem typeEquiv_mem_one (S : EmbeddingType K) :
    1 ∈ (typeEquiv K τ S).val ↔ τ ∈ S.val := Iff.rfl

end SharedLean.CM
