import ColmezArithmetic.OrdinaryBlocks

/-!
# The ordinary Hessian bound for an integral theta frame

Only the smooth multiplicative comparisons are geometric inputs.
The smoothness of the logarithmic Hessian and the integrality of the
linear term are consequences, including for mixed directions.
-/

noncomputable section
namespace Colmez.Local

open New MvPowerSeries Ordinary

variable {σ τ : Type} [Fintype σ] [Fintype τ] {p : ℕ} [hp : Fact p.Prime]

namespace SmoothChart

omit [Fintype σ] in
theorem inverse {u : τ → MvPowerSeries σ ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)
    {V : MvPowerSeries σ ℂ_[p]} (hv : V.constantCoeff = 1) (hV : V ∈ functions u hu) :
    V⁻¹ ∈ functions u hu := by
  obtain ⟨f, rfl⟩ := (mem_iff u hu).mp hV
  rw [origin_subst _ hu] at hv
  have hc : f.constantCoeff = 1 := Subtype.ext hv
  have h : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
  obtain ⟨g, hg⟩ := h.exists_right_inv
  refine (mem_iff u hu).mpr ⟨g, ?_⟩
  apply (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [origin_subst _ hu, hv]; exact one_ne_zero :
    constantCoeff (subst u (seriesToCp f)) ≠ 0)).mpr
  rw [mul_comm, ← subst_mul (hasSubst_of_constantCoeff_zero hu), ← map_mul, hg, map_one,
    ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hu), map_one]

end SmoothChart

namespace Ordinary

/-- Smooth parameters with integral invariant vector fields. -/
structure Parameters (σ τ : Type) [Fintype τ] (p : ℕ) [Fact p.Prime] where
  u : τ → MvPowerSeries σ ℂ_[p]
  zero : ∀ i, (u i).constantCoeff = 0
  invariant : ∀ i j, pderiv j (u i) ∈ SmoothChart.functions u zero

namespace Parameters

variable (A : Parameters σ τ p)

def base : DifferentialRing σ p := SmoothChart.ring A.u A.zero A.invariant

def cubeRing : DifferentialRing (Triple σ) p :=
  SmoothChart.ring (SmoothChart.triple A.u) (SmoothChart.triple_zero A.zero)
    (SmoothChart.triple_derivative A.zero A.invariant)

/-- A smooth comparison unit in the three copies of the chart. -/
def Comparison (V : MvPowerSeries (Triple σ) ℂ_[p]) : Prop :=
  V.constantCoeff = 1 ∧ V ∈ A.cubeRing.ring

variable {A} {V : MvPowerSeries (Triple σ) ℂ_[p]}

theorem Comparison.gradient (h : A.Comparison V) (i : Triple σ) :
    Ordinary.gradient V i ∈ A.cubeRing.ring :=
  A.cubeRing.ring.mul_mem (A.cubeRing.derivative V h.2 i)
    (SmoothChart.inverse (SmoothChart.triple_zero A.zero) h.1 h.2)

theorem Comparison.hessian (h : A.Comparison V) (i j : Triple σ) :
    Ordinary.hessian V i j ∈ A.cubeRing.ring :=
  A.cubeRing.derivative _ (h.gradient i) j

end Parameters

/-- Smooth comparisons supplied by the cube, inversion, and adjunction
for a normalized frame. The adjunction element can depend on i and j. -/
structure FrameData (A : Parameters σ τ p) (U : MvPowerSeries σ ℂ_[p]) : Prop where
  normalized : U.constantCoeff = 1
  cube : ∃ V, A.Comparison V ∧ Cube U V
  inverse : ∃ V, A.Comparison V ∧ Inversion U V
  rosati : ∀ i j, ∃ (a b : σ → ℂ_[p]) (V : MvPowerSeries (Triple σ) ℂ_[p]),
    ‖a i - b j‖ = 1 ∧ A.Comparison V ∧ Adjunction U V a b

namespace FrameData

variable {A : Parameters σ τ p} {U : MvPowerSeries σ ℂ_[p]} (d : FrameData A U)

include d

theorem first (hodd : ¬p ∣ 2) (i : σ) : ‖(gradient U i).constantCoeff‖ ≤ 1 := by
  obtain ⟨V, hV, h⟩ := d.inverse
  have he := A.cubeRing.origin _ (hV.gradient (0, i))
  have h2 : ‖(2 : ℂ_[p])‖ = 1 := by
    have hz : padicValNat p 2 = 0 := Nat.padicValNat_def.trans (multiplicity_eq_zero_of_not_dvd hodd)
    simpa [hz] using
      norm_natCast_eq_inv_pow_padicValNat (p := p) (by decide : (2 : ℕ) ≠ 0)
  rwa [← h.origin d.normalized hV.1, norm_mul, norm_neg, h2, one_mul] at he

theorem second (i j : σ) : ‖(hessian U i j).constantCoeff‖ ≤ 1 := by
  obtain ⟨a, b, V, ha, hV, h⟩ := d.rosati i j
  have he := A.cubeRing.origin _ (hV.hessian (0, i) (1, j))
  rwa [← h.origin d.normalized hV.1, norm_mul, ha, one_mul] at he

theorem smooth_hessian (i j : σ) : hessian U i j ∈ A.base.ring := by
  obtain ⟨V, hV, h⟩ := d.cube
  rw [h.difference d.normalized hV.1]
  exact A.base.ring.add_mem
    (SmoothChart.restrict A.zero _ (hV.hessian (0, i) (1, j)))
    (SmoothChart.constant _ A.zero (d.second i j))

end FrameData
end Ordinary
end Colmez.Local
