import ColmezArithmetic.SeparationTateFinite
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Choosing a bottom generator in each norm class by size

Minimize the sum of archimedean absolute values among the integral
polarized generators in a given norm class. There can be ties. Every
minimizer lies in a single finite set depending only on the field.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.BottomFactor
variable {F : Type} [Field F] [CMType F]

def size (x : F) : ℝ := ∑ φ : F →+* ℂ, ‖φ x‖

def Minimal (x : BottomFactor F) : Prop :=
  ∀ (y : BottomFactor F) (z : F), z ≠ 0 → (y.t : F) = z * star z * x.t →
    size (x.t : F) ≤ size (y.t : F)

theorem size_finite (R : ℝ) : {x : F | IsIntegral ℤ x ∧ size x ≤ R}.Finite := by
  refine (Embeddings.finite_of_norm_le F ℂ R).subset fun x hx => ⟨hx.1,fun φ => ?_⟩
  exact (Finset.single_le_sum (f := fun σ : F →+* ℂ => ‖σ x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)).trans hx.2

theorem exists_minimal (x : BottomFactor F) :
    ∃ (y : BottomFactor F) (z : F), y.Minimal ∧ z ≠ 0 ∧ (y.t : F) = z * star z * x.t := by
  let A : Set F := {v | size v ≤ size (x.t : F) ∧ ∃ (y : BottomFactor F) (z : F),
    (y.t : F) = v ∧ z ≠ 0 ∧ v = z * star z * x.t}
  have hf : A.Finite := by
    refine (size_finite (F := F) (size (x.t : F))).subset ?_
    rintro _ ⟨h,y,z,rfl,_,_⟩
    exact ⟨y.t.property,h⟩
  have hn : A.Nonempty := ⟨x.t,le_rfl,x,1,rfl,one_ne_zero,by simp⟩
  obtain ⟨v,⟨hv,y,z,rfl,hz,he⟩,hmin⟩ := A.exists_min_image size hf hn
  refine ⟨y,z,?_,hz,he⟩
  intro q r hr hq
  by_cases h : size (q.t : F) ≤ size (x.t : F)
  · refine hmin q.t ⟨h,q,r*z,rfl,mul_ne_zero hr hz,?_⟩
    rw [hq,he,star_mul']
    ring
  exact hv.trans (le_of_not_ge h)

theorem finite_minimal (F : Type) [Field F] [CMType F] :
    ∃ U : Finset F, ∀ x : BottomFactor F, x.Minimal → (x.t : F) ∈ U := by
  obtain ⟨D,_,hD⟩ := finite_choice F
  let R := ∑ t ∈ D, size t
  refine ⟨(size_finite (F := F) R).toFinset,fun x hx => (size_finite (F := F) R).mem_toFinset.mpr ?_⟩
  obtain ⟨y,z,hy,hz,he⟩ := hD x
  exact ⟨x.t.property,(hx y z hz he).trans (Finset.single_le_sum (f := size)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hy)⟩

end Colmez.Vacuum.BottomFactor
