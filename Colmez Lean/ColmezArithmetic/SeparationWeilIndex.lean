import ColmezArithmetic.SeparationWeilRiemann

/-!
# Clearing the denominator in a discrete period overgroup

Full rank and discreteness imply equality of ranks, so the quotient
is torsion. This applies also after a complex linear change of axes.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.WeilComparison
variable {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {Λ : Submodule ℤ V} {Γ : Submodule ℤ V}
    [IsFullRankLattice Λ]

theorem multiple_mem [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hle : Λ ≤ Γ)
    {z : V} (hz : z ∈ Γ) : ∃ N : ℕ, N ≠ 0 ∧ N • z ∈ Λ := by
  let J := LinearMap.range (Submodule.inclusion hle)
  let _ := ZLattice.module_finite ℝ Γ
  have hj : Module.finrank ℤ J = Module.finrank ℤ Γ := by
    rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hle),ZLattice.rank ℝ Λ,
      ZLattice.rank ℝ Γ]
  have h₀ := J.finrank_quotient_add_finrank
  rw [hj,add_eq_right] at h₀
  have ht := Module.finrank_eq_zero_iff_isTorsion.mp h₀
  obtain ⟨m,hm⟩ := ht (x := J.mkQ ⟨z,hz⟩)
  have hk : m.val.natAbs • (J.mkQ ⟨z,hz⟩) = 0 := natAbs_nsmul_eq_zero.mpr hm
  rw [← map_nsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hk
  obtain ⟨v,hv⟩ := hk
  refine ⟨m.val.natAbs,Int.natAbs_ne_zero.mpr (nonZeroDivisors.ne_zero m.property),?_⟩
  have eq : (v : V) = m.val.natAbs • z := congrArg Subtype.val hv
  exact eq ▸ v.property

theorem multiple_linear {D : Submodule ℤ W} [IsFullRankLattice D]
    (f : V ≃L[ℂ] W) (hle : ∀ z ∈ Λ, f z ∈ D) {z : V} (hz : f z ∈ D) :
    ∃ N : ℕ, N ≠ 0 ∧ N • z ∈ Λ := by
  let e : V ≃L[ℝ] W := { f.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := f.continuous, continuous_invFun := f.symm.continuous }
  let _ : DiscreteTopology (ZLattice.comap ℝ D e.toLinearMap) :=
    ZLattice.comap_discreteTopology ℝ D (e := e.toLinearMap) e.continuous e.injective
  let _ : IsZLattice ℝ (ZLattice.comap ℝ D e.toLinearMap) :=
    ⟨ZLattice.comap_span_top ℝ D (e := e.toLinearMap) (IsZLattice.span_top (K := ℝ))
      (fun y _ => e.surjective y)⟩
  exact multiple_mem (Γ := ZLattice.comap ℝ D e.toLinearMap) (fun _ h => hle _ h) hz

end Colmez.Vacuum.WeilComparison
