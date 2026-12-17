import ColmezArithmetic.CanonicalSplitting
import SharedLean.CM.CommonEmbeddings
import SharedLean.CM.Inflation

/-!
# A common Galois CM field with prescribed complex embeddings

The elements admitting a simultaneous conjugate under every embedding
form an intermediate field. The compositum of two CM fields is contained
in it because each of the two generating subfields is contained in it.
-/
noncomputable section
open NumberField SharedLean.CM New IntermediateField
open scoped Classical
namespace Colmez.HostField

private def conjugates (L : Type) [Field L] [NumberField L] : IntermediateField ℚ L where
  carrier := {x | ∃ y : L, ∀ σ : L →+* ℂ, σ y = star (σ x)}
  mul_mem' := by
    rintro x z ⟨y,hy⟩ ⟨w,hw⟩
    exact ⟨y * w,fun σ => by rw [map_mul,map_mul,hy,hw,star_mul,mul_comm]⟩
  one_mem' := ⟨1,fun σ => by rw [map_one,star_one]⟩
  add_mem' := by
    rintro x z ⟨y,hy⟩ ⟨w,hw⟩
    exact ⟨y + w,fun σ => by rw [map_add,map_add,hy,hw,star_add]⟩
  zero_mem' := ⟨0,fun σ => by rw [map_zero,star_zero]⟩
  algebraMap_mem' := fun q => ⟨algebraMap ℚ L q,fun σ => by
    rw [RingHom.map_rat_algebraMap,Complex.star_def,RingHom.map_rat_algebraMap]⟩
  inv_mem' := by
    rintro x ⟨y,hy⟩
    exact ⟨y⁻¹,fun σ => by rw [map_inv₀,map_inv₀,hy,star_inv₀]⟩

private theorem cm_le_conjugates {F S : IntermediateField ℚ ℂ}
    [NumberField F] [IsCMField F] [NumberField S] (h : F ≤ S) :
    F ≤ (conjugates S).map S.val := by
  intro z hz
  let i := inclusion h
  let x : F := ⟨z,hz⟩
  refine ⟨i x,?_,rfl⟩
  exact ⟨i (IsCMField.complexConj F x),
    fun τ => IsCMField.complexEmbedding_complexConj F (τ.comp i.toRingHom) x⟩

theorem cm_sup (F T : IntermediateField ℚ ℂ) [NumberField F] [IsCMField F]
    [NumberField T] [IsCMField T] [NumberField ↥(F ⊔ T)] : IsCMField ↥(F ⊔ T) := by
  let S := F ⊔ T
  let := (inclusion (show F ≤ S from le_sup_left)).toAlgebra
  have h : S ≤ (conjugates S).map S.val :=
    sup_le (cm_le_conjugates le_sup_left) (cm_le_conjugates le_sup_right)
  apply New.isCMField_of_forall_exists_conj F
  intro x
  obtain ⟨y,hy,e⟩ := h x.property
  exact (show y = x from Subtype.ext e) ▸ (show y ∈ conjugates S from hy)

theorem common {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsCMField K] (σ : K →ₐ[ℚ] ℂ) (τ : E →ₐ[ℚ] ℂ) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (_ : IsCMField M) (_ : IsGalois ℚ M)
      (i : K →ₐ[ℚ] M) (j : E →ₐ[ℚ] M), M.val.comp i = σ ∧ M.val.comp j = τ := by
  let S := galoisClosureC K ⊔ galoisClosureC E
  have : NumberField S := {}
  have : IsCMField S := cm_sup _ _
  let i := (inclusion (show galoisClosureC K ≤ S from le_sup_left)).comp (splitMark σ)
  let j := (inclusion (show galoisClosureC E ≤ S from le_sup_right)).comp (splitMark τ)
  let u := splitMark S.val
  exact ⟨galoisClosureC S,inferInstance,inferInstance,inferInstance,u.comp i,u.comp j,rfl,rfl⟩

end Colmez.HostField
