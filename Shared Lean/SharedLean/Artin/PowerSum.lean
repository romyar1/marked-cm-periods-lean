import SharedLean.Artin.ResidueTrace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Residue traces for a one-dimensional representation

When a power map has a lift, its trace is the sum over the inertia
coset. This sum vanishes if the character is ramified.
-/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace SharedLean.Artin
variable {G R V : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
  {q : ℕ} {P : Ideal R} {g : G}

theorem LiftsPower.pow (h : LiftsPower P q g) (n : ℕ) : LiftsPower P (q ^ n) (g ^ n) := by
  intro x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ← Ideal.Quotient.eq, Ideal.Quotient.eq.mpr (h _), map_pow,
      Ideal.Quotient.eq.mpr ih, ← map_pow, ← pow_mul, pow_succ]

variable [Fintype G]

def powerSum [AddCommMonoid V] (P : Ideal R) (q : ℕ) (f : G → V) : V :=
  ∑ y : G, if LiftsPower P q y then f y else 0

theorem powerSum_zero [AddCommMonoid V] (f : G → V) (h : ∀ y : G, ¬ LiftsPower P q y) :
    powerSum P q f = 0 := by simp [powerSum, h]

theorem LiftsPower.sum [AddCommMonoid V] (h : LiftsPower P q g) (f : G → V) :
    powerSum P q f = ∑ i : P.inertia G, f (i.val * g) := by
  rw [← sum_subtype (univ.filter (· ∈ P.inertia G)) (by simp) (fun i : G => f (i * g)), sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun i => ?_
  change _ = if LiftsPower P q (i * g) then f (i * g) else 0
  simp only [h.coset]

theorem powerSum_smul [AddCommMonoid V] (f : G → V) (hf : ∀ x y, f (x * y * x⁻¹) = f y)
    (x : G) : powerSum (x • P) q f = powerSum P q f := by
  symm
  refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun y => ?_
  have he : LiftsPower (x • P) q (x * y * x⁻¹) ↔ LiftsPower P q y := by
    simpa only [inv_inv] using LiftsPower.conjugate_iff (P := P) (q := q) (g := y) x⁻¹
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, he, hf]

variable {k : Type*} [Field k]

theorem character_sum (χ : G →* k) :
    ∑ i : G, χ i = if ∀ i, χ i = 1 then (Fintype.card G : k) else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    have he : χ i * ∑ j, χ j = 1 * ∑ j, χ j := by
      rw [one_mul, mul_sum]
      simp_rw [← map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft i) _ _ fun _ => rfl
    exact (mul_eq_mul_right_iff.mp he).resolve_left hi

def localValue (P : Ideal R) (χ : G →* k) (g : G) :=
  if ∀ i : P.inertia G, χ i.val = 1 then χ g else 0

theorem LiftsPower.sum_character (h : LiftsPower P q g) (χ : G →* k) :
    powerSum P q χ = (Fintype.card (P.inertia G) : k) * localValue P χ g := by
  rw [h.sum]
  simp_rw [map_mul]
  rw [← sum_mul]
  have hs := character_sum (χ.comp (P.inertia G).subtype)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hs
  rw [hs, localValue]
  by_cases hi : ∀ i : P.inertia G, χ i.val = 1 <;>
    simp only [hi, forall_const, ↓reduceIte, zero_mul, mul_zero]

theorem LiftsPower.sum_character_pow (h : LiftsPower P q g) (χ : G →* k) {n : ℕ} (hn : n ≠ 0) :
    powerSum P (q ^ n) χ = (Fintype.card (P.inertia G) : k) * (localValue P χ g) ^ n := by
  rw [(h.pow n).sum_character]
  unfold localValue
  split <;> simp [hn]

end SharedLean.Artin
