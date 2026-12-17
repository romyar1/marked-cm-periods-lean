import ColmezArithmetic.SeparationRefineTensor

/-!
# Product period lattices and analytic pullback along a face
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {X Y : Scheme.{0}} {I : Type} {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I}
    {q : W → (Spec (of ℂ) ⟶ Y)} (F : AnalyticFrame p L) (f : Y ⟶ X)
    (m : W →L[ℂ] V) (he : ∀ z, q z ≫ f = p (m z))

def triplePeriods (Λ : Submodule ℤ V) : Submodule ℤ (Fin 3 → V) where
  carrier := {x | ∀ i, x i ∈ Λ}
  add_mem' := fun hx hy i => add_mem (hx i) (hy i)
  zero_mem' := fun _ => zero_mem _
  smul_mem' := fun c _ hx i => Λ.smul_mem c (hx i)

instance tripleFull (Λ : Submodule ℤ V) [IsFullRankLattice Λ] :
    IsFullRankLattice (triplePeriods Λ) := by
  let e : triplePeriods Λ ≃ₜ (Fin 3 → Λ) := {
    toFun := fun z i => ⟨z.val i,z.property i⟩
    invFun := fun z => ⟨fun i => (z i).val,fun i => (z i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_pi fun i =>
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  have : DiscreteTopology (triplePeriods Λ) := e.discreteTopology_iff.mpr inferInstance
  have : IsZLattice ℝ (triplePeriods Λ) := by
    constructor
    rw [eq_top_iff]
    intro z _
    rw [← Finset.univ_sum_single z]
    apply Submodule.sum_mem
    intro i _
    have h : z i ∈ Submodule.span ℝ (Λ : Set V) := by
      rw [IsZLattice.span_top (K := ℝ) (L := Λ)]
      trivial
    have h' := Submodule.apply_mem_span_image_of_mem_span (LinearMap.single ℝ (fun _ : Fin 3 => V) i) h
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨v,hv,rfl⟩ j
    change (Pi.single i v : Fin 3 → V) j ∈ Λ
    by_cases he : j = i
    · simpa [he] using hv
    · simp [Pi.single_eq_of_ne he]
  exact inferInstance

namespace AnalyticFrame

include he in
theorem over_face {z : W} {i : I} (hi : LandsIn (q z) ((L.pull f).opens i)) :
    LandsIn (p (m z)) (L.opens i) := by
  rw [← he]
  exact landsIn_preimage.mp hi

def face : AnalyticFrame q (L.pull f) where
  value z j := F.value (m z) j
  nonzero z j hj := F.nonzero _ j (over_face f m he hj)
  analytic z j hj := (F.analytic _ j (over_face f m he hj)).comp (m.analyticAt z)
  transition z i j hi hj := by
    change F.value (m z) i * L.transition i j _ (q z ≫ f) = F.value (m z) j
    rw [he]
    exact F.transition _ i j (over_face f m he hi) (over_face f m he hj)

theorem transforms_face {Λ : Submodule ℤ V} {Γ : Submodule ℤ W} {a : V → V → ℂ}
    (hm : ∀ l ∈ Γ, m l ∈ Λ) (h : F.Transforms Λ a) :
    (F.face f m he).Transforms Γ (fun l z => a (m l) (m z)) := by
  intro l hl z i hi
  change F.value (m (z+l)) i = _
  rw [map_add]
  exact h _ (hm l hl) _ _ (over_face f m he hi)

end AnalyticFrame
end Colmez.Vacuum
