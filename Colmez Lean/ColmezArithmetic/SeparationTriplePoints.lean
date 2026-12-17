import ColmezArithmetic.SeparationTripleLines
import ColmezArithmetic.SeparationTripleLattice
import Lib.Shimura.Uniformisation.HolomorphicPair

/-!
# The marked exponential on the triple product
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
namespace Refinement

theorem smooth_prod {S : Scheme.{0}} {A D : Over S} {m n : ℕ}
    (ha : SmoothOfRelativeDimension m A.hom) (hd : SmoothOfRelativeDimension n D.hom) :
    SmoothOfRelativeDimension (n + m) (A ⊗ D).hom :=
  inferInstanceAs (SmoothOfRelativeDimension (n + m)
    (Limits.pullback.fst A.hom D.hom ≫ A.hom))

variable {S : Scheme.{0}} {A : Over S} [AddObj A] {T : Over S}
    {V : Type} [FinComplexSpace V] (e : V →+ (T ⟶ A))

def tripleMap : (Fin 3 → V) →+ (T ⟶ Triple A) where
  toFun z := lift (e (z 0)) (lift (e (z 1)) (e (z 2)))
  map_zero' := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Pi.zero_apply,lift_fst,AddMonObj.zero_comp,map_zero]
    rw [lift_snd,AddMonObj.zero_comp]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Pi.zero_apply,lift_fst,lift_snd,AddMonObj.zero_comp,map_zero]
  map_add' x y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Pi.add_apply,lift_fst,add_comp,map_add]
    simp only [lift_snd,add_comp]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Pi.add_apply,lift_fst,lift_snd,add_comp,map_add]

theorem triple_first (z : Fin 3 → V) : tripleMap e z ≫ first A = e (z 0) :=
  lift_fst _ _
theorem triple_second (z : Fin 3 → V) : tripleMap e z ≫ second A = e (z 1) := by
  simp [tripleMap,second]
theorem triple_third (z : Fin 3 → V) : tripleMap e z ≫ third A = e (z 2) := by
  simp [tripleMap,third]

theorem triple_onto (he : Function.Surjective e) : Function.Surjective (tripleMap e) := by
  intro y
  obtain ⟨z₀,h₀⟩ := he (y ≫ first A)
  obtain ⟨z₁,h₁⟩ := he (y ≫ second A)
  obtain ⟨z₂,h₂⟩ := he (y ≫ third A)
  refine ⟨![z₀,z₁,z₂],?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact (triple_first _ _).trans h₀
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact (triple_second _ _).trans h₁
  · rw [Category.assoc,Category.assoc]
    exact (triple_third _ _).trans h₂

theorem triple_ker {Λ : Submodule ℤ V} (hk : ∀ z, e z = 0 ↔ z ∈ Λ) (z : Fin 3 → V) :
    tripleMap e z = 0 ↔ z ∈ triplePeriods Λ := by
  constructor
  · intro h i
    rw [← hk]
    fin_cases i
    · change e (z 0) = 0
      rw [← triple_first,h,first,AddMonObj.zero_comp]
    · change e (z 1) = 0
      rw [← triple_second,h,second,AddMonObj.zero_comp]
    · change e (z 2) = 0
      rw [← triple_third,h,third,AddMonObj.zero_comp]
  intro h
  have hh (i : Fin 3) : e (z i) = 0 := (hk _).mpr (h i)
  change lift (e (z 0)) (lift (e (z 1)) (e (z 2))) = _
  rw [hh,hh,hh]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst,AddMonObj.zero_comp]
  rw [lift_snd,AddMonObj.zero_comp]
  apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst,lift_snd,AddMonObj.zero_comp]

theorem triple_hol {R : CommRingCat} {X : Over (Spec R)} [AddObj X]
    {b : Spec (of ℂ) ⟶ Spec R} (u : V →+ (Over.mk b ⟶ X))
    (h : ∀ z, HolomorphicAt (fun w => (u w).left) z) (z : Fin 3 → V) :
    HolomorphicAt (fun w => (tripleMap u w).left) z := by
  have hp (i : Fin 3) : HolomorphicAt (fun w : Fin 3 → V => (u (w i)).left) z :=
    (h _).comp ((ContinuousLinearMap.proj i : (Fin 3 → V) →L[ℂ] V).analyticAt z)
  exact (hp 0).pair_over_spec ((hp 1).pair_over_spec (hp 2))

end Refinement
end Colmez.Vacuum
