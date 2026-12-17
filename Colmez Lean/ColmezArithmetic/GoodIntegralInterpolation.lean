import ColmezArithmetic.GoodCongruenceLimit
import ColmezArithmetic.GoodRowApproximation
import ColmezArithmetic.GoodPolynomialLimit

/-!
# Integral interpolation in an arbitrary uniformizer on a common residue row
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Filter Topology Polynomial
open scoped Classical
attribute [local instance] periodPrime

variable {E I : Type} [Field E] [NumberField E] (p : Nat.Primes)
    (φ : E →+* PadicAlgCl p.val) (σ : I → E →+* PadicAlgCl p.val)

private theorem residue_exponent :
    ∃ q : ℕ, 1 < q ∧ p.val ∣ q ∧ ∀ b : 𝓞 E, b ^ q - b ∈ (placeOfEmb φ).asIdeal := by
  let w := placeOfEmb φ
  let q := p.val ^ w.asIdeal.inertiaDeg ℤ
  have := padic_place_liesOver φ
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  have hq : 1 < q := one_lt_pow₀ p.property.one_lt (w.asIdeal.inertiaDeg_pos ℤ).ne'
  have hd : p.val ∣ q := dvd_pow_self _ (w.asIdeal.inertiaDeg_pos ℤ).ne'
  have hf (b : 𝓞 E) : b ^ q - b ∈ w.asIdeal := by
    have hc : q = Fintype.card (𝓞 E ⧸ w.asIdeal) := by
      unfold q
      rw [Ideal.pow_inertiaDeg,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
    rw [← Ideal.Quotient.eq,map_pow,hc]
    exact FiniteField.pow_card _
  exact ⟨q,hq,hd,hf⟩

private theorem approximation_limit {F : Type} [NormedAddCommGroup F]
    (f g : ℕ → F) {u : F} (hf : Tendsto f atTop (𝓝 u))
    (he : ∀ n, ‖f n - g n‖ < 1 / (n+1 : ℝ)) : Tendsto g atTop (𝓝 u) := by
  have he' : Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (he n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using hf.sub he'

set_option maxHeartbeats 650000 in
/-- No ramification bound or monogeneity assumption. At any finite
family of embeddings above the same residue embedding, the values of
every CM integer interpolate in the values of a uniformizer with
coefficients integral in the completed algebraic closure. -/
theorem integral_interpolation (S : Finset I)
    (hw : ∀ i ∈ S, placeOfEmb (σ i) = placeOfEmb φ)
    (hr : ∀ i ∈ S, ∀ j ∈ S, ∀ b,
       ‖(integralAt p (σ i) b : ℂ_[p.val]) - integralAt p (σ j) b‖ < 1)
    {z : 𝓞 E} (hz : z ∈ (placeOfEmb φ).asIdeal) (hz' : z ∉ (placeOfEmb φ).asIdeal ^ 2)
    (x : 𝓞 E) :
    ∃ P : (valRingCp p.val)[X], ∀ i ∈ S,
      (eval (integralAt p (σ i) z) P).val = (integralAt p (σ i) x).val := by
  let w := placeOfEmb φ
  obtain ⟨q,hq,hd,hf⟩ := residue_exponent p φ
  let α := fun i => integralAt p (σ i)
  choose y P hy hP using fun n : ℕ =>
    row_approximation S α (w := w.asIdeal) inferInstance w.ne_bot hz hz' hq hd hf hr x
      (show (0 : ℝ) < 1 / (n+1 : ℝ) by positivity) n
  refine polynomial_limit S (fun i => α i z) (fun i => (α i x).val) P (fun i hi => ?_)
  have hc : Tendsto (fun n => (α i (y n)).val) atTop (𝓝 (α i x).val) :=
    congruence_limit p (σ i) (z := z) (by rw [hw i hi]; exact hz)
      (by rw [hw i hi]; exact hz') (fun n => by rw [hw i hi]; exact hy n)
  exact approximation_limit _ _ hc (fun n => hP n i hi)

end Colmez.Local.Good
