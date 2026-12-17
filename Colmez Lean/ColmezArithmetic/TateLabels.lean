import ColmezArithmetic.SeparationVacuumTate

/-!
# The conjugate labels depend only on the marked embeddings

Equal restrictions give the same permutation of the infinite places
and the same choice of complex embedding above each of them.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum
variable {E : Type} [Field E] [W : CMType E]

omit W in
private theorem label_ext {p r : PlaceEmbedding E}
    (h : p.Φ = r.Φ) : p = r := by
  cases p
  cases r
  congr

theorem matching_labels {ρ τ : ℂ ≃+* ℂ}
    (h : ∀ (v : InfinitePlace E) x, ρ (Φ v x) = τ (Φ v x)) :
    placeEquivOfRingEquiv E ρ = placeEquivOfRingEquiv E τ ∧
    (CMType.conjBy (E := E) ρ).toPlaceEmbedding = (CMType.conjBy (E := E) τ).toPlaceEmbedding := by
  have he (v : InfinitePlace E) : ρ.toRingHom.comp (Φ v) = τ.toRingHom.comp (Φ v) :=
    RingHom.ext (h v)
  have hp : placeEquivOfRingEquiv E ρ = placeEquivOfRingEquiv E τ :=
    Equiv.ext fun v => congrArg InfinitePlace.mk (he v)
  refine ⟨hp,label_ext ?_⟩
  funext w
  change ρ.toRingHom.comp (Φ ((placeEquivOfRingEquiv E ρ).symm w)) =
    τ.toRingHom.comp (Φ ((placeEquivOfRingEquiv E τ).symm w))
  rw [hp,he]

theorem fixed_labels {ρ : ℂ ≃+* ℂ}
    (h : ∀ (v : InfinitePlace E) x, ρ (Φ v x) = Φ v x) :
    placeEquivOfRingEquiv E ρ = Equiv.refl _ ∧
      (CMType.conjBy (E := E) ρ).toPlaceEmbedding = W.toPlaceEmbedding := by
  have he (v : InfinitePlace E) : ρ.toRingHom.comp (Φ v) = Φ v := RingHom.ext (h v)
  have hp : placeEquivOfRingEquiv E ρ = Equiv.refl _ :=
    Equiv.ext fun v => (congrArg InfinitePlace.mk (he v)).trans (mk_Φ v)
  refine ⟨hp,label_ext ?_⟩
  funext w
  change ρ.toRingHom.comp (Φ ((placeEquivOfRingEquiv E ρ).symm w)) = Φ w
  rw [hp,he]
  rfl

end Colmez.Vacuum
