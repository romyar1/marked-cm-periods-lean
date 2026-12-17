import ColmezArithmetic.SeparationMarks

/-!
# Embedding a fixed cyclotomic host and separating its fibres
-/

noncomputable section
namespace Colmez.Vacuum

open NumberField New InfinitePlace IsCyclotomicExtension
open scoped Classical

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]

theorem host_embedding {m n : ℕ} [IsCyclotomicExtension {m} K F] {ζ : E}
    (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (hm : m ∣ n) :
    Nonempty (F →ₐ[K] E) := by
  obtain ⟨d,hd⟩ := hm
  obtain ⟨e⟩ := nonempty_algEquiv_adjoin_of_exists_isPrimitiveRoot {m} K F E
    (by rintro _ rfl _; exact ⟨_,hz.pow hn (hd.trans (mul_comm _ _))⟩)
  exact ⟨(IntermediateField.val _).comp e.toAlgHom⟩

variable [CMType K] [CMType F] [CMType E] [Algebra F E] [IsScalarTower K F E]

theorem host_induced (h₁ : TypeExtends (algebraMap K F)) (h₂ : TypeExtends (algebraMap K E)) :
    TypeExtends (algebraMap F E) := by
  intro u
  let σ := (Φ u).comp (algebraMap F E)
  obtain ⟨v,hv⟩ := h₁.lift_mark (u.comap (algebraMap K E))
  have he : σ.comp (algebraMap K F) = (Φ v).comp (algebraMap K F) := by
    unfold σ
    rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq K F E,h₂.chosen,hv]
  let ρ : MarkFiber K (Φ v) 1 := ⟨σ,he,by simp⟩
  exact ⟨InfinitePlace.mk σ,(congrArg Subtype.val ((markEquiv h₁ v 1).apply_symm_apply ρ)).symm⟩

omit [CMType K] in
theorem host_separates {ζ : E} (h : TypeExtends (algebraMap F E))
    (hg : Algebra.adjoin K {ζ} = ⊤)
    (u v : InfinitePlace E) (hu : u.comap (algebraMap F E) = v.comap (algebraMap F E))
    (he : Φ u ζ = Φ v ζ) : u = v := by
  have hf : (Φ u).comp (algebraMap F E) = (Φ v).comp (algebraMap F E) := by
    rw [h.chosen,h.chosen,hu]
  have hk : (Φ u).comp (algebraMap K E) = (Φ v).comp (algebraMap K E) := by
    rw [IsScalarTower.algebraMap_eq K F E,← RingHom.comp_assoc,hf,RingHom.comp_assoc]
  let : Algebra K ℂ := ((Φ v).comp (algebraMap K E)).toAlgebra
  let f : E →ₐ[K] ℂ := ⟨Φ u,RingHom.congr_fun hk⟩
  let g : E →ₐ[K] ℂ := ⟨Φ v,fun _ => rfl⟩
  have hc : f = g := AlgHom.ext_of_adjoin_eq_top hg (by rintro _ rfl; exact he)
  exact (mk_Φ u).symm.trans ((congrArg InfinitePlace.mk
    (show Φ u = Φ v from congrArg AlgHom.toRingHom hc)).trans (mk_Φ v))

end Colmez.Vacuum
