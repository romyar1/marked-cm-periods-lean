import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Lifting a spanning family from the special fibre of a free module
-/

noncomputable section
namespace Colmez.Local.Good

open IsLocalRing Finset
open scoped Classical
variable {R T A : Type} [CommRing R] [IsLocalRing R]

def specialVector (v : T → R) : T → ResidueField R := fun t => residue R (v t)

theorem specialVector_surjective :
    Function.Surjective (specialVector (T := T) (R := R)) := by
  intro v
  choose c hc using fun t => residue_surjective (v t)
  exact ⟨c,funext hc⟩

private theorem span_special_lift (c : A → T → R) {v : T → ResidueField R}
    (hv : v ∈ Submodule.span (ResidueField R) (Set.range fun a => specialVector (c a))) :
    ∃ w ∈ Submodule.span R (Set.range c), specialVector w = v := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    exact ⟨c a,Submodule.subset_span (Set.mem_range_self _),rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,by ext; simp [specialVector]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact ⟨x+y,Submodule.add_mem _ hx hy,by ext; simp [specialVector]⟩
  | smul a _ _ hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := residue_surjective a
    exact ⟨b • x,Submodule.smul_mem _ b hx,by ext; simp [specialVector]⟩

theorem span_top_of_special [Fintype T] (c : A → T → R)
    (hc : Submodule.span (ResidueField R) (Set.range fun a => specialVector (c a)) = ⊤) :
    Submodule.span R (Set.range c) = ⊤ := by
  apply eq_top_iff.mpr
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (show maximalIdeal R ≤ Ring.jacobson R by rw [ringJacobson_eq_maximalIdeal])
  intro v _
  obtain ⟨w,hw,he⟩ := span_special_lift c (v := specialVector v) (by rw [hc]; trivial)
  refine Submodule.mem_sup.mpr ⟨w,hw,v-w,?_,add_sub_cancel _ _⟩
  have hf : (∑ t, (v-w) t • Pi.single t (1 : R)) = v-w := by
    ext t
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hf]
  apply Submodule.sum_mem
  intro t _
  refine Submodule.smul_mem_smul ((residue_eq_zero_iff _).mp ?_) Submodule.mem_top
  rw [Pi.sub_apply,map_sub,sub_eq_zero]
  exact congrFun he.symm t

end Colmez.Local.Good
