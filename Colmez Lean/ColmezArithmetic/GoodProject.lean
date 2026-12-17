import ColmezArithmetic.GoodSlope
import ColmezArithmetic.GoodResidue

/-!
# Projecting the cube and adjunction identities onto each ray

The two-variable factor is first split by the integer grading
s·deg(X) − r·deg(Y). The weight-zero piece is exactly the scalar
series on the primitive direction (r,s). Its coefficients are found
without division by any nonunit.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MatrixFactors MvPowerSeries Fixed

variable {K : Type} [CommRing K] {F G : MvPowerSeries Bool K} {r s : ℕ}

def project (r s : ℕ) (F : MvPowerSeries Bool K) : PowerSeries K :=
  slice r s (balanced (slope r s) F)

@[simp] theorem project_origin (r s : ℕ) (F : MvPowerSeries Bool K) :
    PowerSeries.coeff 0 (project r s F) = F.constantCoeff := by simp [project]

theorem project_mul (hr : 0 < r) (hc : r.Coprime s) (hf : F.constantCoeff = 1)
    (hg : G.constantCoeff = 1) : project r s (F * G) = project r s F * project r s G := by
  rw [project,balanced_mul _ hf hg]
  exact slice_mul hr hc (fun _ hd => balanced_support _ hf hd)
    (fun _ hd => balanced_support _ hg hd)

theorem slice_rescale (r s : ℕ) (F : MvPowerSeries Bool K) (v : Bool → K) :
    slice r s (rescale v F) =
      PowerSeries.rescale (v false ^ r * v true ^ s) (slice r s F) := by
  ext n
  rw [coeff_slice,PowerSeries.coeff_rescale,coeff_slice,coeff_rescale,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_bool]
  simp [multiples_apply, mul_pow, pow_mul, mul_comm]

theorem project_rescale (r s : ℕ) (hf : F.constantCoeff = 1) (v : Bool → K) :
    project r s (rescale v F) =
      PowerSeries.rescale (v false ^ r * v true ^ s) (project r s F) := by
  rw [project,balanced_rescale _ hf,slice_rescale]
  rfl

variable {p : ℕ} [Fact p.Prime] {F G : MvPowerSeries Bool ℂ_[p]}

theorem project_integral (r s : ℕ) (h : Integral F) :
    project r s F ∈ integralSeries (valRingCp p) := by
  apply mem_integralSeries_iff.mpr
  intro n
  rw [project,coeff_slice]
  exact mem_valRingCp.mpr (h.balance _ _)

theorem project_comparison (hr : 0 < r) (hc : r.Coprime s)
    (hg : G.constantCoeff = 1) (he : Equivalent F G) :
    Compared (integralSeries (valRingCp p)) (project r s F) (project r s G) := by
  obtain ⟨U,hU,hu,rfl⟩ := he
  exact ⟨_,project_integral _ _ hu,project_mul hr hc hU hg⟩

/-- Integral multiples in the two independent arguments. -/
def pair (x y : ℂ_[p]) : Bool → ℂ_[p] := fun i => if i then y else x

def AxisCube (F : MvPowerSeries Bool ℂ_[p]) : Prop :=
  ∀ x y : valRingCp p,
    Equivalent (rescale (pair ((x : ℂ_[p]) + (y : ℂ_[p])) 1) F)
      (rescale (pair x 1) F * rescale (pair y 1) F) ∧
    Equivalent (rescale (pair 1 ((x : ℂ_[p]) + (y : ℂ_[p]))) F)
      (rescale (pair 1 x) F * rescale (pair 1 y) F)

theorem project_additive (hr : 0 < r) (hc : r.Coprime s)
    (hf : F.constantCoeff = 1) (h : AxisCube F) :
    PowerAdditive (valRingCp p) (project r s F) r ∧
    PowerAdditive (valRingCp p) (project r s F) s := by
  constructor <;> intro x y
  · have he := project_comparison hr hc (by simp [hf]) (h x y).1
    rw [project_mul hr hc (by simp [hf]) (by simp [hf])] at he
    simpa only [project_rescale r s hf,pair,Bool.false_eq_true,↓reduceIte,
      one_pow,mul_one] using he
  · have he := project_comparison hr hc (by simp [hf]) (h x y).2
    rw [project_mul hr hc (by simp [hf]) (by simp [hf])] at he
    simpa only [project_rescale r s hf,pair,Bool.false_eq_true,↓reduceIte,
      one_pow,one_mul] using he

theorem project_adjoint (hr : 0 < r) (hc : r.Coprime s) (hf : F.constantCoeff = 1)
    (x y : ℂ_[p]) (he : Equivalent (rescale (pair x 1) F) (rescale (pair 1 y) F)) :
    Compared (integralSeries (valRingCp p))
      (PowerSeries.rescale (x ^ r) (project r s F))
      (PowerSeries.rescale (y ^ s) (project r s F)) := by
  have hh := project_comparison hr hc (by simp [hf]) he
  simpa only [project_rescale r s hf,pair,Bool.false_eq_true,↓reduceIte,one_pow,
    one_mul,mul_one] using hh

end Colmez.Local.Good
