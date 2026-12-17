import ColmezArithmetic.GoodNakayamaRows
import ColmezArithmetic.GoodLocalMap

/-!
# Reduction of a lattice identified by its coordinate norm
-/

noncomputable section
namespace Colmez.Local.Good

open New IsLocalRing
open scoped Classical

variable {T M : Type} {p : ℕ} [Fact p.Prime]

/-- A family in the completed field spans the standard integral
lattice. Both directions of the equality are used in the reduction. -/
def CoordinateLattice (v : M → T → ℂ_[p]) : Prop :=
  ∀ y : T → ℂ_[p], y ∈ Submodule.span (valRingCp p) (Set.range v) ↔ ∀ t, ‖y t‖ ≤ 1

private theorem reduced_spanning {R : Type} [CommRing R] [IsLocalRing R]
    (u : M → T → R) (hu : Submodule.span R (Set.range u) = ⊤) :
    Submodule.span (ResidueField R) (Set.range fun m => specialVector (u m)) = ⊤ := by
  let D := Submodule.span (ResidueField R) (Set.range fun m => specialVector (u m))
  apply eq_top_iff.mpr
  intro y hy
  clear hy
  obtain ⟨w,rfl⟩ := specialVector_surjective y
  have hw : w ∈ Submodule.span R (Set.range u) := by rw [hu]; trivial
  change specialVector w ∈ D
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨m,rfl⟩ := hv
    exact Submodule.subset_span ⟨m,rfl⟩
  | zero =>
    rw [show specialVector (0 : T → R) = 0 by ext; simp [specialVector]]
    exact D.zero_mem
  | add v w _ _ hv hw =>
    have he : specialVector (v+w) = specialVector v + specialVector w := by
      ext; simp [specialVector]
    rw [he]
    exact D.add_mem hv hw
  | smul r v _ hv =>
    have he : specialVector (r • v) = residue R r • specialVector v := by
      ext; simp [specialVector]
    rw [he]
    exact D.smul_mem _ hv

theorem CoordinateLattice.reduction {v : M → T → ℂ_[p]} (H : CoordinateLattice v) :
    ∃ u : M → T → valRingCp p, (∀ m t, (u m t : ℂ_[p]) = v m t) ∧
      Submodule.span (ResidueField (valRingCp p)) (Set.range fun m => specialVector (u m)) = ⊤ := by
  let u : M → T → valRingCp p := fun m t =>
    ⟨v m t,mem_valRingCp.mpr ((H _).mp (Submodule.subset_span ⟨m,rfl⟩) t)⟩
  let f : (T → valRingCp p) →ₗ[valRingCp p] (T → ℂ_[p]) :=
    { toFun := fun y t => (y t).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f :=
    fun _ _ he => funext fun t => Subtype.ext (congrFun he t)
  refine ⟨u,fun _ _ => rfl,reduced_spanning u (eq_top_iff.mpr ?_)⟩
  apply (Submodule.map_le_map_iff_of_injective hf _ _).mp
  rw [Submodule.map_top,Submodule.map_span,← Set.range_comp]
  change LinearMap.range f ≤ Submodule.span (valRingCp p) (Set.range v)
  rintro _ ⟨y,rfl⟩
  exact (H _).mpr (fun t => mem_valRingCp.mp (y t).prop)

end Colmez.Local.Good
