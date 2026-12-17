import ColmezArithmetic.SeparationIntegralStage
import ColmezArithmetic.TypeEnumeration

/-!
# Marking the type before the scheme is chosen

The place labels depend only on the CM type and its splitting field.
After constructing a model with this enumeration they are the marked
axes of the model.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E K : Type} [Field E] [CMType E]
    [Field K] [NumberField K] [IsGalois ℚ K]

theorem exists_placeLabels (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E) (ρ : E →ₐ[ℚ] K)
    (h : ∀ v : InfinitePlace E, (Φ v).toRatAlgHom ∈ S.val) :
    ∃ j : InfinitePlace E ≃ Fin (typeDimension η S),
      ∀ v, η.comp (typeLabel η S (j v)) = (Φ v).toRatAlgHom := by
  have hits (v : InfinitePlace E) : ∃ i, η.comp (typeLabel η S i) = (Φ v).toRatAlgHom := by
    obtain ⟨τ,hτ⟩ := embedding_lift η ρ (Φ v).toRatAlgHom
    have ht : τ ∈ Set.range (typeLabel η S) := by
      rw [typeLabel_range]
      change η.comp τ ∈ S.val
      rw [hτ]
      exact h v
    obtain ⟨i,rfl⟩ := ht
    exact ⟨i,hτ⟩
  choose f hf using hits
  have inj : Function.Injective f := by
    intro v w hv
    have eq := (hf v).symm.trans ((congrArg (fun k => η.comp (typeLabel η S k)) hv).trans (hf w))
    have he := congrArg (fun τ : E →ₐ[ℚ] ℂ => InfinitePlace.mk τ.toRingHom) eq
    change InfinitePlace.mk (Φ v) = InfinitePlace.mk (Φ w) at he
    rwa [mk_Φ,mk_Φ] at he
  have card : 2 * typeDimension η S = 2 * Fintype.card (InfinitePlace E) := (typeDimension_eq η S ρ).trans (New.finrank_eq_two_mul_card_infinitePlace E)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin]; omega⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

namespace ChosenBottom.Stage
variable {F : Type} [Field F] [NumberField F]

section
variable {G : Type} [Field G] [NumberField G] {ι : G →ₐ[ℚ] Qbar}
    {ω : Qbar →ₐ[ℚ] ℂ} {T : EmbeddingType F} {τ : F →ₐ[ℚ] G}
    {a : ChosenBottom T ((ω.comp ι).comp τ)} {x : ℕ}
    (s : a.Stage x) (m : MarkedSplitting ω ι τ s.field)
    (B : CMModel (ω.comp m.ι) (s.field.induce T))

theorem markedAxes_unique (b : InfinitePlace s.L ≃ Fin B.n)
    (h : ∀ v, (ω.comp m.ι).comp (B.τ (b v)) = (Φ v).toRatAlgHom) :
    s.markedAxes m B = b := by
  apply Equiv.ext
  intro v
  apply B.distinct
  exact AlgHom.ext fun x => (ω.comp m.ι).injective
    (AlgHom.congr_fun ((s.index_spec m B v).trans (h v).symm) x)

end
end ChosenBottom.Stage
end Colmez
