import ColmezArithmetic.GoodCoordinateLattice

/-!
# Testing an integral coordinate lattice on the unit vectors
-/

noncomputable section
namespace Colmez.Local.Good

open New Finset
open scoped Classical

variable {I M : Type} {p : ℕ} [Fact p.Prime]

/-- Integrality of all coordinates ensures one inclusion. For the
reverse inclusion it suffices to hit a unit multiple of each axis. -/
theorem coordinateLattice_of_units [Fintype I] [DecidableEq I]
    {v : M → I → ℂ_[p]} (hv : ∀ m i, ‖v m i‖ ≤ 1)
    (hu : ∀ i, ∃ (m : M) (d : ℂ_[p]), ‖d‖ = 1 ∧ v m = Pi.single i d) :
    CoordinateLattice v := by
  let D := Submodule.span (valRingCp p) (Set.range v)
  intro y
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m,rfl⟩ := hx
      exact hv m
    | zero => simp
    | add x z _ _ hx hz =>
      intro i
      rw [Pi.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) (hz i))
    | smul r x _ hx =>
      intro i
      change ‖(r : ℂ_[p]) * x i‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_valRingCp.mp r.prop)).trans (hx i)
  intro hy
  have hs (i : I) : Pi.single i (y i) ∈ D := by
    obtain ⟨m,d,hd,he⟩ := hu i
    have hd' : d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hd.symm)
    have hq : ‖y i / d‖ ≤ 1 := by rw [norm_div,hd,div_one]; exact hy i
    let r : valRingCp p := ⟨y i / d,mem_valRingCp.mpr hq⟩
    have hr : r • v m = Pi.single i (y i) := by
      rw [he]
      funext j
      rw [Pi.smul_apply]
      by_cases h : j = i
      · subst j
        rw [Pi.single_eq_same,Pi.single_eq_same]
        exact div_mul_cancel₀ _ hd'
      rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,smul_zero]
    rw [← hr]
    exact D.smul_mem _ (Submodule.subset_span ⟨m,rfl⟩)
  have he : (∑ i, Pi.single i (y i)) = y := by
    ext j
    simp [Pi.single_apply]
  rw [← he]
  exact D.sum_mem (fun i _ => hs i)

end Colmez.Local.Good
