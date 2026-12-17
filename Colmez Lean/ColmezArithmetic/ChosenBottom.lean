import ColmezArithmetic.SeparationChebotarev
import ColmezArithmetic.EvaluationTower

/-!
# A fixed bottom field with the prescribed type and marked lift

The input to the period theorem uses sets of embeddings. The adelic
constructions choose a representative at each infinite place. We pass
between these conventions and choose the auxiliary prime at the same time.
-/
noncomputable section
open NumberField New SharedLean.CM
open scoped Classical
namespace Colmez

section Types
variable {E : Type} [Field E] [NumberField E]

def Represents (S : EmbeddingType E) (t : CMType E) : Prop :=
  ∀ v : InfinitePlace E, (@New.Φ E _ t.toPlaceEmbedding v).toRatAlgHom ∈ S.val

theorem exists_representatives [IsCMField E] (S : EmbeddingType E) :
    ∃ t : CMType E, Represents S t := by
  have h (v : InfinitePlace E) : ∃ σ : E →+* ℂ,
      InfinitePlace.mk σ = v ∧ σ.toRatAlgHom ∈ S.val := by
    by_cases hv : v.embedding.toRatAlgHom ∈ S.val
    · exact ⟨_, v.mk_embedding, hv⟩
    · exact ⟨ComplexEmbedding.conjugate v.embedding,
        (InfinitePlace.mk_conjugate_eq _).trans v.mk_embedding, (S.property _).mpr hv⟩
  choose e he hm using h
  exact ⟨{ Φ := e, mk_Φ := he }, hm⟩

theorem Represents.place {S : EmbeddingType E} {t : CMType E} (h : Represents S t)
    {η : E →ₐ[ℚ] ℂ} (hη : η ∈ S.val) :
    @New.Φ E _ t.toPlaceEmbedding (InfinitePlace.mk η.toRingHom) = η.toRingHom := by
  let v := InfinitePlace.mk η.toRingHom
  have he : InfinitePlace.mk η.toRingHom = InfinitePlace.mk (@New.Φ E _ t.toPlaceEmbedding v) :=
    (New.mk_Φ v).symm
  rcases InfinitePlace.mk_eq_iff.mp he with h' | h'
  · exact h'.symm
  · have hm := h v
    rw [← h'] at hm
    exact False.elim ((S.property η).mp hm hη)

/-- All the fixed arithmetic choices, including an actual place of
the bottom field restricting to the original mark. -/
structure ChosenBottom (S : EmbeddingType E) (η : E →ₐ[ℚ] ℂ) where
  [t : CMType E]
  matchType : Represents S t
  F : Type
  [fieldF : Field F]
  [typeF : CMType F]
  data : BottomData E F
  refined : RefinedBottom data
  v : InfinitePlace F
  restriction : (Φ v).comp data.embedding = η.toRingHom

attribute [instance] ChosenBottom.fieldF ChosenBottom.typeF

theorem exists_chosen_bottom [IsCMField E] (S : EmbeddingType E) (η : E →ₐ[ℚ] ℂ)
    (hη : η ∈ S.val) : Nonempty (ChosenBottom S η) := by
  obtain ⟨t, ht⟩ := exists_representatives S
  obtain ⟨F, hF, tF, d, ⟨b⟩, v, hv⟩ := exists_refined_bottom (InfinitePlace.mk η.toRingHom)
  exact ⟨⟨ht, F, d, b, v, hv.trans (ht.place hη)⟩⟩

namespace ChosenBottom
variable {S : EmbeddingType E} {η : E →ₐ[ℚ] ℂ} (a : ChosenBottom S η)

def field : Overfield η := by
  let := a.t
  exact { L := a.F
          incl := a.data.embedding.toRatAlgHom
          lift := (Φ a.v).toRatAlgHom
          restriction := AlgHom.ext fun x => RingHom.congr_fun a.restriction x }

theorem induced : Represents (a.field.induce S) a.typeF := by
  let := a.t
  intro v
  obtain ⟨w, hw⟩ := a.data.induced v
  change ((@New.Φ a.F _ a.typeF.toPlaceEmbedding v).comp a.data.embedding).toRatAlgHom ∈ S.val
  rw [hw]
  exact a.matchType w

end ChosenBottom
end Types

section Splitting
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

/-- A simultaneous splitting field in the absolute closure with a
specified complex realization of both embeddings. -/
structure MarkedSplitting (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (τ : E →ₐ[ℚ] K) (F : Overfield ((ω.comp j).comp τ)) where
  M : Type
  [fieldM : Field M]
  [numberM : NumberField M]
  [galoisM : IsGalois ℚ M]
  incl : K →ₐ[ℚ] M
  ι : M →ₐ[ℚ] Qbar
  ρ : F.L →ₐ[ℚ] M
  compatible : ι.comp incl = j
  lift : (ω.comp ι).comp ρ = F.lift
  square : ρ.comp F.incl = incl.comp τ

attribute [instance] MarkedSplitting.fieldM MarkedSplitting.numberM MarkedSplitting.galoisM

theorem exists_marked_splitting (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (τ : E →ₐ[ℚ] K) (F : Overfield ((ω.comp j).comp τ)) :
    Nonempty (MarkedSplitting ω j τ F) := by
  let M := (galoisClosureC K ⊔ galoisClosureC F.L : IntermediateField ℚ ℂ)
  let : NumberField M := {}
  let ρ : F.L →ₐ[ℚ] M := (IntermediateField.inclusion (show galoisClosureC F.L ≤ M from
    le_sup_right)).comp (toGaloisClosureC F.L F.lift.toRingHom)
  let k : K →ₐ[ℚ] M := (IntermediateField.inclusion (show galoisClosureC K ≤ M from
    le_sup_left)).comp (toGaloisClosureC K (ω.comp j).toRingHom)
  let i₀ : M →ₐ[ℚ] Qbar := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := (embeddingEquiv M (ω.comp i₀)).surjective M.val
  let ι := i₀.comp g.toAlgHom
  have hi : ω.comp ι = M.val := hg
  refine ⟨⟨M, k, ι, ρ, ?_, ?_, ?_⟩⟩
  · exact AlgHom.ext fun x => ω.injective (AlgHom.congr_fun hi (k x))
  · rw [hi]
    rfl
  · exact AlgHom.ext fun x => M.val.injective (AlgHom.congr_fun F.restriction x)

end Splitting
end Colmez
