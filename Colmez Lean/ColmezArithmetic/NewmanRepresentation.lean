import Colmez.Inertia
import Colmez.ThinEuler
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The local Artin coefficients in §11.2

For a representation of a finite group the inertia average is the trace
of a power of the induced Frobenius on the fixed subspace. The absolute
bound and convergence also hold when the chosen elements and subgroups
vary with the prime.
-/

noncomputable section
open Finset Module ArithmeticFunction
open scoped Classical

namespace Colmez
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (I : Subgroup G) {g : G}

/-- The Frobenius endomorphism on the inertia-fixed subspace. -/
def inertiaFrob (hg : g ∈ Subgroup.normalizer (I : Set G)) :
    End ℂ (Representation.invariants (ρ.comp I.subtype)) :=
  (ρ g).restrict fun v hv i => by
    have hi := (Subgroup.mem_normalizer_iff''.mp hg i.val).mp i.property
    simpa using congr(ρ g $(hv ⟨g⁻¹ * i.val * g, hi⟩))

theorem inertiaFrob_pow_apply (hg : g ∈ Subgroup.normalizer (I : Set G)) (h : ℕ)
    (v : (Representation.invariants (ρ.comp I.subtype))) :
    ((inertiaFrob ρ I hg ^ h) v).val = ρ (g ^ h) v.val := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', pow_succ', map_mul]
    change ρ g (((inertiaFrob ρ I hg ^ h) v).val) = ρ g (ρ (g ^ h) v.val)
    rw [ih]

variable [Fintype G] [FiniteDimensional ℂ V]

/-- Trace of a Frobenius power on inertia invariants, including ramified primes. -/
theorem inertiaMean_eq_trace (hg : g ∈ Subgroup.normalizer (I : Set G)) (h : ℕ) :
    inertiaMean I (g ^ h) ρ.character =
      LinearMap.trace ℂ _ (inertiaFrob ρ I hg ^ h) := by
  let : Invertible (Fintype.card I : ℂ) := invertibleOfNonzero (by
    exact_mod_cast Fintype.card_ne_zero)
  let σ : Representation ℂ I V := ρ.comp I.subtype
  let A : V →ₗ[ℂ] σ.invariants :=
    σ.averageMap.codRestrict σ.invariants σ.averageMap_invariant
  let B : σ.invariants →ₗ[ℂ] V := (ρ (g ^ h)).comp σ.invariants.subtype
  have hAB : A.comp B = inertiaFrob ρ I hg ^ h := by
    ext v
    change σ.averageMap (ρ (g ^ h) v.val) = _
    rw [← inertiaFrob_pow_apply ρ I hg h v]
    exact σ.averageMap_id _ (Subtype.property _)
  rw [← hAB, ← LinearMap.trace_comp_comm']
  change _ = LinearMap.trace ℂ V (ρ (g ^ h) * σ.averageMap)
  simp [inertiaMean, Representation.character, σ, GroupAlgebra.average, _root_.map_sum,
    Finset.mul_sum, map_mul]

/-- The absolute character bound follows from the orders of the eigenvalues. -/
theorem norm_character_le_finrank (g : G) :
    ‖ρ.character g‖ ≤ (finrank ℂ V : ℝ) := by
  have hs := IsAlgClosed.splits (ρ g).charpoly
  rw [Representation.character, End.trace_eq_sum_roots_charpoly_of_splits hs]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨v, hv⟩ := (End.hasEigenvalue_iff_isRoot_charpoly (ρ g) x).mpr
      (Polynomial.isRoot_of_mem_roots hx) |>.exists_hasEigenvector
    have hxn : x ^ orderOf g = 1 := smul_left_injective (R := ℂ) hv.2 <| by
      simp [← hv.pow_apply, ← map_pow]
    exact (Complex.norm_eq_one_of_pow_eq_one hxn (orderOf_pos g).ne').le
  · simp [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

theorem norm_inertiaMean_le (g : G) {u : G → ℂ} {C : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ C) : ‖inertiaMean I g u‖ ≤ C := by
  have hc : 0 < (Fintype.card I : ℝ) := by positivity
  rw [inertiaMean, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset I)) => hu (g * i.val))

variable (D : FrobeniusData G)

/-- The compatibility required of Frobenius lifts at primes. -/
def FrobeniusData.Normalizes (E : FrobeniusData G) : Prop :=
  ∀ p : ℕ, p.Prime → E.frobenius p ∈ Subgroup.normalizer (E.inertia p : Set G)

/-- The Euler coefficient computed directly on the representation space. -/
theorem eulerCoeff_character_prime_pow (hD : D.Normalizes) {p h : ℕ}
    (hp : p.Prime) (hh : 0 < h) :
    eulerCoeff (D.coeff ρ.character) (p ^ h) =
      LinearMap.trace ℂ _ (inertiaFrob ρ (D.inertia p) (hD p hp) ^ h) * Real.log p := by
  rw [eulerCoeff_prime_pow _ hp hh, FrobeniusData.coeff, inertiaMean_eq_trace ρ _ (hD p hp)]

theorem norm_eulerCoeff_character_le (n : ℕ) :
    ‖eulerCoeff (D.coeff ρ.character) n‖ ≤ (finrank ℂ V : ℝ) * vonMangoldt n := by
  rw [eulerCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right (norm_inertiaMean_le _ _ (norm_character_le_finrank ρ))
    vonMangoldt_nonneg

/-- Absolute convergence, for an arbitrary function on the finite group. -/
theorem FrobeniusData.summable (u : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (eulerCoeff (D.coeff u)) s := by
  obtain ⟨g, _, hmax⟩ := exists_max_image univ (fun g => ‖u g‖) univ_nonempty
  have h := (LSeriesSummable_vonMangoldt hs).smul (‖u g‖ : ℂ)
  rw [LSeriesSummable, ← summable_norm_iff] at h ⊢
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le s ?_)
  simp only [eulerCoeff, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_norm]
  exact mul_le_mul_of_nonneg_right
    (norm_inertiaMean_le _ _ (fun x => hmax x (mem_univ _))) (abs_nonneg _)

end Colmez
