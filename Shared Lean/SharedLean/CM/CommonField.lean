import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Simultaneous finite extensions inside a fixed ambient field

An assertion valid over all sufficiently large number subfields can
be imposed simultaneously on a finite family. A distinguished embedding
of a given number field can be retained in the common extension.
-/
noncomputable section
namespace SharedLean.CM
variable {Ω : Type*} [Field Ω] [CharZero Ω]

def OverFinite (P : ∀ K : IntermediateField ℚ Ω, [NumberField K] → Prop) : Prop :=
  ∃ F : IntermediateField ℚ Ω, NumberField F ∧
    ∀ K : IntermediateField ℚ Ω, ∀ [NumberField K], F ≤ K → P K

namespace OverFinite
variable {P Q : ∀ K : IntermediateField ℚ Ω, [NumberField K] → Prop}

theorem and (hp : OverFinite P) (hq : OverFinite Q) :
    OverFinite (Ω := Ω) (fun K _ => P K ∧ Q K) := by
  obtain ⟨F,hF,h⟩ := hp
  obtain ⟨G,hG,k⟩ := hq
  exact ⟨F ⊔ G,{},fun K _ hs => ⟨h K (le_sup_left.trans hs),k K (le_sup_right.trans hs)⟩⟩

theorem all {I : Type*} [Finite I]
    {R : I → ∀ K : IntermediateField ℚ Ω, [NumberField K] → Prop}
    (h : ∀ i, OverFinite (R i)) :
    OverFinite (Ω := Ω) (fun K _ => ∀ i, R i K) := by
  unfold OverFinite at h
  choose F hF hf using h
  let _ (i : I) : NumberField (F i) := hF i
  exact ⟨⨆ i, F i,{},fun K _ hk i => hf i K ((le_iSup F i).trans hk)⟩

theorem with_embedding (h : OverFinite P) {L : Type*} [Field L] [NumberField L] (σ : L →+* Ω) :
    ∃ (F : IntermediateField ℚ Ω) (_ : NumberField F) (φ : L →+* F),
      F.val.toRingHom.comp φ = σ ∧ P F := by
  obtain ⟨K,hK,h⟩ := h
  let i : L →ₐ[ℚ] Ω := { σ with commutes' := fun q => RingHom.map_rat_algebraMap σ q }
  have : FiniteDimensional ℚ i.fieldRange :=
    (AlgEquiv.ofBijective i.rangeRestrict
      ⟨fun _ _ he => i.injective (congrArg Subtype.val he),
        fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩).toLinearEquiv.finiteDimensional
  let F := K ⊔ i.fieldRange
  have hF : NumberField F := {}
  let e : i.fieldRange →ₐ[ℚ] F := IntermediateField.inclusion le_sup_right
  exact ⟨F,hF,(e.comp i.rangeRestrict).toRingHom,rfl,h F le_sup_left⟩

end OverFinite
end SharedLean.CM
