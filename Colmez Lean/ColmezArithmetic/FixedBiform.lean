import ColmezArithmetic.FixedSingle

/-!
# The second multiplicative difference and the cube comparison

All differences are taken on the initial Cartier disc. Scaling
coordinates in the closed unit disc preserves integral comparisons.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset

variable {σ K : Type} [NormedField K] [IsUltrametricDist K]
    {F G : MvPowerSeries σ K} {u v : σ → K}

def Bounded (u : σ → K) : Prop := ∀ i, ‖u i‖ ≤ 1

omit [IsUltrametricDist K] in
theorem Integral.rescale_le (h : Integral (rescale v F)) (huv : ∀ i, ‖u i‖ ≤ ‖v i‖) :
    Integral (rescale u F) := by
  intro d
  have hh := h d
  simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow] at hh ⊢
  apply le_trans _ hh
  gcongr with i
  exact huv i

omit [IsUltrametricDist K] in
theorem Integral.shrink (h : Integral F) (hu : Bounded u) : Integral (rescale u F) := by
  apply Integral.rescale_le (v := (1 : σ → K))
  · simpa using h
  · intro i; simpa using hu i

omit [IsUltrametricDist K] in
theorem Equivalent.shrink (h : Equivalent F G) (hu : Bounded u) :
    Equivalent (rescale u F) (rescale u G) := by
  obtain ⟨U,hU,hU',rfl⟩ := h
  exact ⟨_, by rw [rescale_origin, hU], hU'.shrink hu, map_mul ..⟩

theorem Equivalent.integral (h : Equivalent F G) (hG : Integral G) : Integral F := by
  obtain ⟨U,_,hu,rfl⟩ := h
  exact hu.mul hG

variable (F) (x y : σ → K)

/-- B evaluated at two diagonal linear maps of the Lie variables. -/
def biform : MvPowerSeries σ K :=
  rescale (x + y) F * (rescale x F * rescale y F)⁻¹

/-- The cube comparison on three integral diagonal maps. -/
def Cube : Prop :=
  ∀ x y z : σ → K, Bounded x → Bounded y → Bounded z →
    Equivalent (biform F (x + y) z) (biform F x z * biform F y z)

omit [IsUltrametricDist K] in
theorem biform_comm : biform F x y = biform F y x := by
  rw [biform, biform, add_comm x, mul_comm (rescale x F)]

variable {F}

omit [IsUltrametricDist K] in
theorem biform_origin (hF : F.constantCoeff = 1) :
    constantCoeff (biform F x y) = 1 := by simp [biform, hF]

omit [IsUltrametricDist K] in
theorem biform_mul (hF : F.constantCoeff = 1) :
    biform F x y * (rescale x F * rescale y F) = rescale (x + y) F := by
  rw [biform, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp [hF]), mul_one]

omit [IsUltrametricDist K] in
theorem biform_zero (hF : F.constantCoeff = 1) : biform F 0 y = 1 := by
  rw [biform, zero_add, rescale_zero_apply, hF, map_one, one_mul,
    MvPowerSeries.mul_inv_cancel _ (by simp [hF])]

omit [IsUltrametricDist K] in
theorem rescale_biform (hF : F.constantCoeff = 1) (u : σ → K) :
    rescale u (biform F x y) = biform F (x * u) (y * u) := by
  have ha : IsUnit (rescale (x * u) F * rescale (y * u) F) :=
    isUnit_iff_constantCoeff.mpr (by simp [hF])
  apply ha.mul_right_cancel
  rw [biform_mul _ _ hF, ← rescale_rescale, ← rescale_rescale F y, ← map_mul, ← map_mul,
    biform_mul _ _ hF, rescale_rescale, add_mul]

end Colmez.Local.Fixed
