import SharedLean.CM.InvertibleLine
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Simultaneous generators with a prime-to-p norm certificate

An integral ideal admits a generator at all places above a prescribed
rational prime. We also produce an integral linear functional on the
ideal whose evaluation at the generator is a rational integer prime
to that prime. Its image ideal measures the discrepancy of norms.
-/
noncomputable section
open NumberField Module
open scoped nonZeroDivisors
namespace SharedLean.CM

theorem invertible_ideal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hi : I ≠ ⊥) : Module.Invertible R I := by
  let K := FractionRing R
  let J : FractionalIdeal R⁰ K := I
  let U := Units.mk0 J (FractionalIdeal.coeIdeal_ne_zero.mpr hi)
  let V := Units.map (FractionalIdeal.coeSubmoduleHom R⁰ K).toMonoidHom U
  let e : I ≃ₗ[R] V := Submodule.equivMapOfInjective (Algebra.linearMap R K)
    (IsFractionRing.injective R K) I
  exact Module.Invertible.congr e.symm

variable {R : Type*} [CommRing R] {I : Ideal R}

theorem dual_commutes (u : Dual R I) (x y : I) :
    u x * (y : R) = u y * (x : R) := by
  have he : (y : R) • x = (x : R) • y :=
    Subtype.ext (mul_comm (y : R) (x : R))
  have h := congrArg u he
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,mul_comm (x : R)] at h
  exact h

theorem dual_image_ideal (u : Dual R I) (x : I) :
    Ideal.span {(x : R)} * LinearMap.range u = Ideal.span {u x} * I := by
  ext z
  rw [Ideal.mem_span_singleton_mul,Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨y,y.prop,(dual_commutes u x y).trans (mul_comm _ _)⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨u ⟨y,hy⟩,⟨⟨y,hy⟩,rfl⟩,(mul_comm _ _).trans (dual_commutes u ⟨y,hy⟩ x)⟩

theorem exists_ideal_evaluation [IsDedekindDomain R] [Module.Finite ℤ R] [CharZero R]
    (hi : I ≠ ⊥) {p : ℕ} (hp : p.Prime) :
    ∃ (u : Dual R I) (x : I) (m : ℤ), (x : R) ≠ 0 ∧ ¬(p : ℤ) ∣ m ∧ u x = (m : R) := by
  have := invertible_ideal hi
  have hpi := Nat.prime_iff_prime_int.mp hp
  have := (Ideal.isPrime_span_singleton_of_prime hpi).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hpi.ne_zero)
  obtain ⟨u,x,m,hm,he⟩ := invertible_at_base (S := R) (M := I) (Ideal.span {(p : ℤ)})
  have hpm := mt Ideal.mem_span_singleton.mpr hm
  have hn : m ≠ 0 := fun h => hpm (h ▸ dvd_zero _)
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hh := congrArg Subtype.val (he ⟨z,hz⟩)
  change u ⟨z,hz⟩ * (x : R) = algebraMap ℤ R m * z at hh
  rw [eq_intCast] at hh
  have hx : (x : R) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hh
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) hz' hh.symm
  refine ⟨u,x,m,hx,hpm,mul_right_cancel₀ hz' ?_⟩
  exact (dual_commutes u x ⟨z,hz⟩).trans hh

end SharedLean.CM
