import Colmez.Comparison

/-! The two local averaging operations in §§2, 9 and 11. The exit count
is a real average of actual indicators. Its Frobenius argument has the
arithmetic orientation, with no inverse on the mark. -/

noncomputable section
open scoped Classical
open Finset SharedLean.CM
namespace Colmez
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- Coefficient in the logarithmic derivative at a fixed inertia coset. -/
def inertiaMean (I : Subgroup G) (g : G) (u : G → ℂ) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ t : I, u (g * t.val)

/-- Multiplying the Frobenius representative on the right by inertia
leaves the average unchanged. -/
theorem inertiaMean_coset (I : Subgroup G) (g : G) (i : I) (u : G → ℂ) :
    inertiaMean I (g * i.val) u = inertiaMean I g u := by
  unfold inertiaMean
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft i) _ _ (by intro j; simp [mul_assoc])

/-- Left and right cosets give the same class-function sum, term by term. -/
theorem inertiaMean_rotate (I : Subgroup G) (g : G) {u : G → ℂ} (h : IsClass u) :
    inertiaMean I g u = (Fintype.card I : ℂ)⁻¹ * ∑ t : I, u (t.val * g) := by
  unfold inertiaMean
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simpa [mul_assoc] using (h i.val (g * i.val)).symm

def exitFraction (S : Set X) (τ : X) (I : Subgroup G) (g s : G) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i : I, if (s * (g * i.val) * s⁻¹) • τ ∈ S then 0 else 1

def meanExit (S : Set X) (τ : X) (I : Subgroup G) (g : G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ s, exitFraction S τ I g s

private theorem average_mem {A : Type*} [Nonempty A] [Fintype A] (f : A → ℝ)
      (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
      (Fintype.card A : ℝ)⁻¹ * ∑ a, f a ∈ Set.Icc (0 : ℝ) 1 := by
    have hp : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun a _ => (hf a).1), ?_⟩
    rw [inv_mul_le_iff₀ hp, mul_one]
    simpa using sum_le_sum (s := univ) (fun a _ => (hf a).2)

theorem meanExit_mem (S : Set X) (τ : X) (I : Subgroup G) (g : G) :
    meanExit S τ I g ∈ Set.Icc (0 : ℝ) 1 := by
  unfold meanExit
  refine average_mem _ fun s => ?_
  unfold exitFraction
  refine average_mem _ fun i => ?_
  split <;> simp

theorem meanExit_complement (S : Set X) (τ : X) (I : Subgroup G) (g : G) :
    (meanExit S τ I g : ℂ) + inertiaMean I g (marked S τ) = 1 := by
  let f := fun (s : G) (i : I) => ind S ((s * (g * i.val) * s⁻¹) • τ)
  have hc (s : G) (i : I) :
      Complex.ofReal (if (s * (g * i.val) * s⁻¹) • τ ∈ S then 0 else 1) = 1 - f s i := by
    by_cases h : (s * (g * i.val) * s⁻¹) • τ ∈ S <;> simp [h, f, ind]
  unfold meanExit exitFraction
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, hc, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    mul_sub, ← mul_sum]
  have e : (Fintype.card G : ℂ)⁻¹ * ((Fintype.card I : ℂ)⁻¹ *
      ((Fintype.card G : ℂ) * (Fintype.card I : ℂ))) = 1 := by
    have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hI : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [e]
  change 1 - _ + (Fintype.card I : ℂ)⁻¹ *
    (∑ i : I, (Fintype.card G : ℂ)⁻¹ * ∑ s : G, f s i) = 1
  rw [← mul_sum, sum_comm (f := f), mul_left_comm, sub_add_cancel]

/-- Section 11.2, including ramified primes. -/
theorem meanExit_formula (S : Set X) (τ : X) (I : Subgroup G) (g : G) :
    2 * (meanExit S τ I g : ℂ) = 1 - inertiaMean I g (oddPart (marked S τ)) := by
  have h (u : G → ℂ) : inertiaMean I g (oddPart u) = 2 * inertiaMean I g u - 1 := by
    simp only [inertiaMean, oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ (show (Fintype.card I : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
    ring
  rw [h]
  linear_combination 2 * meanExit_complement S τ I g

/-- A choice of inertia subgroup and arithmetic Frobenius at each prime.
The natural number index is total for compatibility with von Mangoldt. -/
structure FrobeniusData (G : Type*) [Group G] where
  inertia : ℕ → Subgroup G
  frobenius : ℕ → G

def FrobeniusData.beta (D : FrobeniusData G) (S : Set X) (τ : X) (p h : ℕ) : ℝ :=
  meanExit S τ (D.inertia p) (D.frobenius p ^ h)

def FrobeniusData.coeff (D : FrobeniusData G) (u : G → ℂ) (p h : ℕ) : ℂ :=
  inertiaMean (D.inertia p) (D.frobenius p ^ h) u

theorem FrobeniusData.beta_formula (D : FrobeniusData G) (S : Set X) (τ : X) (p h : ℕ) :
    2 * (D.beta S τ p h : ℂ) = 1 - D.coeff (oddPart (marked S τ)) p h :=
  meanExit_formula S τ _ _

end Colmez
