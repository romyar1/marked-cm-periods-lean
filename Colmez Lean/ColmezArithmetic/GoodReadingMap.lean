import ColmezArithmetic.OrdinaryCube

/-!
# Extending the coefficient field of the cubical and Rosati identities
-/

noncomputable section
namespace Colmez.Local.FrameReading

open MvPowerSeries Ordinary

variable {I K L : Type} [Fintype I] [Field K] [Field L] (ξ : K →+* L)
    {F : MvPowerSeries I K} {V : MvPowerSeries (Triple I) K}

def scalars (a : I → K) : I → L := fun i => ξ (a i)

omit [Fintype I] in
theorem scalars_zero : scalars ξ (0 : I → K) = 0 := by ext i; simp [scalars]

omit [Fintype I] in
theorem scalars_one : scalars ξ (1 : I → K) = 1 := by ext i; simp [scalars]

omit [Fintype I] in
theorem scalars_add (a b : I → K) : scalars ξ (a+b) = scalars ξ a + scalars ξ b := by
  ext i
  simp [scalars]

theorem map_pull (a b c : I → K) (G : MvPowerSeries I K) :
    MvPowerSeries.map ξ (pull a b c G) =
      pull (scalars ξ a) (scalars ξ b) (scalars ξ c) (MvPowerSeries.map ξ G) := by
  simp only [pull,substAlgHom_apply]
  rw [MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero (linear_zero a b c))]
  congr 1
  funext i
  simp [linear,scalars]

omit [Fintype I] in
theorem map_rescale (a : I → K) (G : MvPowerSeries I K) :
    MvPowerSeries.map ξ (rescale a G) = rescale (scalars ξ a) (MvPowerSeries.map ξ G) := by
  rw [rescale_eq_subst,rescale_eq_subst,MvPowerSeries.map_subst (HasSubst.smul_X _)]
  congr 1
  funext i
  simp [scalars,MvPowerSeries.smul_eq_C_mul]

theorem map_cube (h : Cube F V) : Cube (MvPowerSeries.map ξ F) (MvPowerSeries.map ξ V) := by
  have he := congrArg (MvPowerSeries.map ξ) h
  simpa only [Cube,map_mul,map_pull,scalars_one,scalars_zero] using he

theorem map_adjoint {a b : I → K} (h : Adjunction F V a b) :
    Adjunction (MvPowerSeries.map ξ F) (MvPowerSeries.map ξ V) (scalars ξ a) (scalars ξ b) := by
  have he := congrArg (MvPowerSeries.map ξ) h
  simpa only [Adjunction,map_mul,map_pull,scalars_one,scalars_zero] using he

omit [Fintype I] in
theorem map_graph {q : I → K} {W : MvPowerSeries I K}
    (h : F ^ 2 * rescale q F = W * rescale (1+q) F) :
    MvPowerSeries.map ξ F ^ 2 * rescale (scalars ξ q) (MvPowerSeries.map ξ F) =
      MvPowerSeries.map ξ W * rescale (1+scalars ξ q) (MvPowerSeries.map ξ F) := by
  have he := congrArg (MvPowerSeries.map ξ) h
  simpa only [map_mul,map_pow,map_rescale,scalars_add,scalars_one] using he

end Colmez.Local.FrameReading
