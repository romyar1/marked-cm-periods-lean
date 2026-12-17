import ColmezArithmetic.GoodUnscaled

/-!
# The product in disjoint sets of variables

Drop the singleton label on each rank-one series and insert its
variables in the corresponding matrix cell. This commutes with the
chosen field comparison, including the completion embedding.
-/
noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {I T m n : Type} [Fintype I] [Fintype T] [Fintype m] [Fintype n]
    {U : MvPowerSeries I ℂ_[p]} {A : Parameters I T p}

omit [Fintype T] [Fintype m] [Fintype n] in
theorem compare_cell (φ : ℂ →+* ℂ_[p]) (c : m × n) (F : MvPowerSeries (I × Unit) ℂ) :
    MvPowerSeries.map φ (rename (fun q : I × Unit => (q.1,c)) F) =
      injectCell c (MvPowerSeries.map φ (rename Prod.fst F)) := by
  have h (G : MvPowerSeries I ℂ_[p]) :
      injectCell c G = rename (fun i : I => (i,c)) G := (rename_eq_subst _ _).symm
  rw [h,rename_map,rename_rename]
  rfl

theorem smoothMatrix_product (φ : ℂ →+* ℂ_[p])
    (V : m × n → MvPowerSeries (I × Unit) ℂ)
    (hv : ∀ c, SmoothDisplacement A U (MvPowerSeries.map φ (rename Prod.fst (V c)))) :
    SmoothMatrix A U (MvPowerSeries.map φ
      (∏ c, rename (fun q : I × Unit => (q.1,c)) (V c))) := by
  refine ⟨1,fun _ c => MvPowerSeries.map φ (rename Prod.fst (V c)),
    fun _ => 1,?_,fun _ => hv⟩
  rw [map_prod,Fintype.sum_unique]
  simp [compare_cell]

end Colmez.Local.Good
