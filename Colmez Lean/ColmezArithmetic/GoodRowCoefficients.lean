import ColmezArithmetic.GoodIntegralInterpolation
import ColmezArithmetic.GoodRowRemainder

/-!
# Integral polynomial coefficients for the residue row of a finite embedding
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Finset
open scoped Classical
attribute [local instance] periodPrime

variable {E I : Type} [Field E] [NumberField E] (p : Nat.Primes)
    (φ : E →+* PadicAlgCl p.val) (σ : I → E →+* PadicAlgCl p.val)

set_option maxHeartbeats 600000 in
theorem row_coefficients (S : Finset I) (n : ℕ)
    (α : 𝓞 E → I → ℂ_[p.val]) (hα : ∀ b i, α b i = (integralAt p (σ i) b).val)
    (hw : ∀ i ∈ S, placeOfEmb (σ i) = placeOfEmb φ)
    (hr : ∀ i ∈ S, ∀ a : 𝓞 E, ‖σ i a - φ a ^ (p.val ^ n)‖ < 1)
    {z : 𝓞 E} (hz : z ∈ (placeOfEmb φ).asIdeal) (hz' : z ∉ (placeOfEmb φ).asIdeal ^ 2)
    (x : 𝓞 E) :
    ∃ c : Fin S.card → valRingCp p.val, ∀ i ∈ S,
      α x i = ∑ k, (c k : ℂ_[p.val]) * α z i ^ k.val := by
  have h (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (a : 𝓞 E) :
      ‖(integralAt p (σ i) a : ℂ_[p.val]) - integralAt p (σ j) a‖ < 1 := by
    change ‖UniformSpace.Completion.coeRingHom (σ i a) -
      UniformSpace.Completion.coeRingHom (σ j a)‖ < 1
    rw [← map_sub]
    apply (PadicComplex.norm_extends p.val _).trans_lt
    have hh := hr j hj a
    rw [norm_sub_rev] at hh
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hr i hi a) hh)
  obtain ⟨P,hP⟩ := integral_interpolation p φ σ S hw h hz hz' x
  obtain ⟨c,hc⟩ := row_remainder S (fun i => integralAt p (σ i) z) P
  refine ⟨c,fun i hi => ?_⟩
  simp only [hα]
  exact (hP i hi).symm.trans (hc i hi)

end Colmez.Local.Good
