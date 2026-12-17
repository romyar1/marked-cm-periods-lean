import ColmezArithmetic.GoodPolynomial
import ColmezArithmetic.GoodResidue

/-!
# From scalar additivity to the universal two-variable comparison

The quotient F(xT)F(yT)/F((x+y)T) has polynomial coefficients in
x and y. Integral scalar values force integral coefficients. It can
therefore be specialized at any pair of integral jets.
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixFactors PowerSeries

variable {K J L : Type} [Field K] [CommRing J] [CommRing L]

def ratio (φ : K →+* J) (F : PowerSeries K) (x y : J) : PowerSeries J :=
  rescale x (F.map φ) * rescale y (F.map φ) * rescale (x + y) (PowerSeries.map φ F⁻¹)

theorem map_ratio (φ : K →+* J) (ψ : J →+* L) (F : PowerSeries K) (x y : J) :
    PowerSeries.map ψ (ratio φ F x y) = ratio (ψ.comp φ) F (ψ x) (ψ y) := by
  simp only [ratio, map_mul, ← rescale_map, map_add]
  rfl

def universal (F : PowerSeries K) : PowerSeries (MvPolynomial Bool K) :=
  ratio MvPolynomial.C F (MvPolynomial.X false) (MvPolynomial.X true)

theorem eval_universal (φ : K →+* J) (z : Bool → J) (F : PowerSeries K) (n : ℕ) :
    MvPolynomial.eval₂Hom φ z (coeff n (universal F)) =
      coeff n (ratio φ F (z false) (z true)) := by
  have he : (MvPolynomial.eval₂Hom φ z).comp MvPolynomial.C = φ :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  rw [← coeff_map, universal, map_ratio, he, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']

variable {p : ℕ} [Fact p.Prime] {F : PowerSeries ℂ_[p]}

theorem integral_universal (h₀ : coeff 0 F = 1)
    (ha : MatrixFactors.Additive (valRingCp p) F) (n : ℕ) (y : Bool → valRingCp p) :
    MvPolynomial.eval (fun i => (y i : ℂ_[p])) (coeff n (universal F)) ∈ valRingCp p := by
  change MvPolynomial.eval₂Hom (RingHom.id _) _ _ ∈ _
  rw [eval_universal, ratio]
  obtain ⟨u,hu,h⟩ := ha (y false) (y true)
  change coeff n (rescale (y false : ℂ_[p]) F * rescale (y true : ℂ_[p]) F *
    rescale ((y false : ℂ_[p]) + y true) F⁻¹) ∈ _
  rw [h,mul_assoc,← map_mul, PowerSeries.mul_inv_cancel _
    (by rw [← coeff_zero_eq_constantCoeff,h₀]; exact one_ne_zero),map_one,mul_one]
  exact mem_integralSeries_iff.mp hu n

theorem ratio_mem (h₀ : coeff 0 F = 1) (ha : MatrixFactors.Additive (valRingCp p) F)
    (S : Subring J) (φ : ℂ_[p] →+* J) (hφ : ∀ a ∈ valRingCp p, φ a ∈ S)
    {x y : J} (hx : x ∈ S) (hy : y ∈ S) (n : ℕ) :
    coeff n (ratio φ F x y) ∈ S := by
  let z : Bool → J := fun i => if i then y else x
  have hz : ∀ i, z i ∈ S := by rintro (_|_) <;> assumption
  have h := integral_substitution S φ hφ z hz _ (integral_universal h₀ ha n)
  rw [eval_universal] at h
  exact h

end Colmez.Local.Good
