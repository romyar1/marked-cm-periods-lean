import ColmezArithmetic.GoodPointMap

/-!
# The first jet of a power series as a map to dual numbers
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open TrivSqZeroExt Tate.FormalInverse
open scoped Matrix

variable {T R K : Type} [Fintype T] [CommRing R] [CommRing K] (φ : R →+* K) (v : T → K)

def jetVal (f : MvPowerSeries T R) : TrivSqZeroExt K K :=
  ⟨φ f.constantCoeff,∑ i, φ (constantCoeff (pderiv i f)) * v i⟩

@[simp] theorem jetVal_fst (f : MvPowerSeries T R) :
    (jetVal φ v f).fst = φ f.constantCoeff := rfl

@[simp] theorem jetVal_snd (f : MvPowerSeries T R) :
    (jetVal φ v f).snd = ∑ i, φ (constantCoeff (pderiv i f)) * v i := rfl

/-- Evaluate a power series at an infinitesimal vector over a scalar
extension. The finite sum is the directional derivative at zero. -/
def jet : MvPowerSeries T R →+* TrivSqZeroExt K K where
  toFun := jetVal φ v
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext <;> simp [add_mul,Finset.sum_add_distrib]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    rw [snd_mul]
    change (∑ i, φ (constantCoeff (pderiv i (f * g))) * v i) =
      φ f.constantCoeff * (∑ i, φ (constantCoeff (pderiv i g)) * v i) +
      (∑ i, φ (constantCoeff (pderiv i f)) * v i) * φ g.constantCoeff
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      map_add,map_mul,map_mul]
    ring

theorem jet_apply (f : MvPowerSeries T R) : jet φ v f = jetVal φ v f := rfl

theorem jet_C (r : R) : jet φ v (C r) = inl (φ r) := by
  apply TrivSqZeroExt.ext <;> simp [jet_apply]

theorem jet_X (t : T) : jet φ v (X t) = inr (v t) := by
  apply TrivSqZeroExt.ext <;> simp [jet_apply,pderiv_X,Pi.single_apply]

theorem jet_snd (F : T → MvPowerSeries T R) (t : T) :
    (jet φ v (F t)).snd = ((jac F).map φ *ᵥ v) t := by
  change (∑ i, φ (constantCoeff (pderiv i (F t))) * v i) = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
  simp [jac_apply]

end Colmez.Local.SeriesPoint
