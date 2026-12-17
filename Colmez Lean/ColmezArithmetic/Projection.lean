import ColmezArithmetic.Axis

/-! Recover every coordinate projection from the full-axis identity.
The proof uses multiplication in the type lattice and cancellation
of nonzero ideals. -/
noncomputable section
open New.Colmez Finset
namespace Colmez
variable {A R ι : Type*} [CommRing A] [CommRing R] [DecidableEq ι] (τ : ι → A →+* R)

theorem eigenIdeal_mul_le (i : ι) (s t : Finset ι) :
    eigenIdeal τ i s * eigenIdeal τ i t ≤ eigenIdeal τ i (s ∪ t) := by
  rw [Ideal.mul_le]
  rintro _ ⟨x, hx, rfl, hxs⟩ _ ⟨y, hy, rfl, hyt⟩
  refine ⟨x * y, mul_mem_typeLattice τ hx hy, rfl, fun j hj => ?_⟩
  rw [Pi.mul_apply]
  rcases mem_union.mp hj with h | h
  · rw [hxs j h, zero_mul]
  · rw [hyt j h, mul_zero]

variable [IsDedekindDomain R] [Fintype ι]

def FullProduct (i : ι) : Prop :=
  eigenIdeal τ i (univ.erase i) = ∏ j ∈ univ.erase i, diffIdeal (τ i) (τ j)

theorem subset_projection (hi : Function.Injective τ) (i : ι) (he : FullProduct τ i)
    (s : Finset ι) (his : i ∉ s) :
    eigenIdeal τ i s = ∏ j ∈ s, diffIdeal (τ i) (τ j) := by
  let t := univ.erase i \ s
  have ht : s ∪ t = univ.erase i := by
    ext j
    by_cases h : j = i
    · subst j; simp [t, his]
    · simp [t, h]
  have hd : Disjoint s t := disjoint_sdiff_self_right
  have hn : (∏ j ∈ t, diffIdeal (τ i) (τ j)) ≠ (0 : Ideal R) := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact diffIdeal_ne_bot (fun h => (mem_erase.mp (mem_sdiff.mp hj).1).1 (hi h).symm)
  refine le_antisymm ?_ (prod_diffIdeal_le_eigenIdeal τ i s)
  have hmul : eigenIdeal τ i s * (∏ j ∈ t, diffIdeal (τ i) (τ j)) ≤
      (∏ j ∈ s, diffIdeal (τ i) (τ j)) * (∏ j ∈ t, diffIdeal (τ i) (τ j)) := by
    rw [← prod_union hd, ht, ← show _ = _ from he, ← ht]
    exact (Ideal.mul_mono le_rfl (prod_diffIdeal_le_eigenIdeal τ i t)).trans
      (eigenIdeal_mul_le τ i s t)
  rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right hn, Ideal.dvd_iff_le] at hmul
  exact hmul

end Colmez
