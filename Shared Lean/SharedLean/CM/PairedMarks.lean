import SharedLean.CM.Galois
import Mathlib.Tactic.Tauto

/-!
# Two CM types agreeing only at the prescribed mark

The two marked types through a given complex embedding can be chosen
opposite at every other place, without a normality assumption.
-/
noncomputable section
open NumberField
open scoped Classical
namespace SharedLean.CM
variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

omit [IsCMField E] in
theorem bar_twice (x : E →ₐ[ℚ] ℂ) : bar E (bar E x) = x :=
  AlgHom.ext fun a => by simp

theorem bar_moves (x : E →ₐ[ℚ] ℂ) : bar E x ≠ x := by
  intro h
  apply (conjugation E).nontrivial
  refine AlgEquiv.ext fun y => x.injective ?_
  exact (IsCMField.complexEmbedding_complexConj E x.toRingHom y).trans (AlgHom.congr_fun h y)

theorem embeddingType_exists (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    Nonempty (EmbeddingType E) := by
  let e := Fintype.equivFin (E →ₐ[ℚ] ℂ)
  refine ⟨⟨{y | e y < e (bar E y)},fun y => ?_⟩⟩
  change e (bar E y) < e (bar E (bar E y)) ↔ ¬e y < e (bar E y)
  rw [bar_twice,not_lt,lt_iff_le_and_ne]
  exact and_iff_left (e.injective.ne (bar_moves y))

def markType (x : E →ₐ[ℚ] ℂ) (s : Set (E →ₐ[ℚ] ℂ)) (hs : ∀ y, bar E y ∈ s ↔ y ∉ s) :
    EmbeddingType E :=
  ⟨{y | y = x ∨ (y ≠ bar E x ∧ y ∈ s)},fun y => by
    have h : bar E y = x ↔ y = bar E x :=
      ⟨fun e => by rw [← e,bar_twice],fun e => by rw [e,bar_twice]⟩
    have hin : Function.Injective (bar E) := Function.Involutive.injective bar_twice
    change bar E y = x ∨ (bar E y ≠ bar E x ∧ bar E y ∈ s) ↔
      ¬ (y = x ∨ (y ≠ bar E x ∧ y ∈ s))
    rw [h,show bar E y ≠ bar E x ↔ y ≠ x from not_congr hin.eq_iff,hs]
    have hn : y = x → y ≠ bar E x := fun eq => eq ▸ (bar_moves x).symm
    tauto⟩

theorem opposite_marked_types (x : E →ₐ[ℚ] ℂ) :
    ∃ S T : EmbeddingType E, x ∈ S.val ∧ x ∈ T.val ∧
      ∀ y, ind S.val y + ind T.val y = 1 + (ind {x} y - ind {bar E x} y) := by
  obtain ⟨S⟩ := embeddingType_exists E
  refine ⟨markType x S.val S.property,markType x S.valᶜ (fun y => not_congr (S.property y)),
    Or.inl rfl,Or.inl rfl,fun y => ?_⟩
  by_cases hx : y = x
  · subst y
    simp [markType,ind,(bar_moves x).symm]
  by_cases hy : y = bar E x
  · simp [markType,ind,hy,bar_moves]
  by_cases hs : y ∈ S.val <;> simp [markType,ind,hx,hy,hs]

end SharedLean.CM
