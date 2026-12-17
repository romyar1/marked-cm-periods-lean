import Mathlib.Tactic.LinearCombination
import SharedLean.CM.CoprimeScalar
import Mathlib.Algebra.Star.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
# An integral multiplier of square rational norm on a chosen half

Assume u vanishes at one prime from each conjugate pair over p and
p divides u times its conjugate. For w = p + u², the relative norm
of w is p times an element v prime to p. A rational multiple of v
prime to p clears the denominators in p w / conjugate(w).
-/
namespace SharedLean.CM
variable {R : Type*} [CommRing R] [StarRing R] {p : ℕ}

def SelectsHalf (p : ℕ) (u : R) : Prop :=
  ∀ P : Ideal R, P.IsMaximal → (p : R) ∈ P → (u ∈ P ↔ star u ∉ P)

theorem balanced_clearer (hp : p.Prime) (hne : Ideal.span {(p : R)} ≠ ⊤)
    (hf : ∀ z : R, z ≠ 0 → Finite (R ⧸ Ideal.span {z}))
    {u t : R} (hu : SelectsHalf p u) (ht : u * star u = p * t) :
    ∃ (z : R) (m : ℕ), p.Coprime m ∧ z * star z = ((p * m : ℕ) : R) ^ 2 ∧
      ∀ P : Ideal R, P.IsMaximal → (p : R) ∈ P → (z ∈ P ↔ u ∈ P) := by
  classical
  let w : R := p + u ^ 2
  let v : R := p * (1 + t ^ 2) + (u ^ 2 + star u ^ 2)
  have hw : w * star w = p * v := by
    simp only [w,v,star_add,star_natCast,star_pow]
    linear_combination (u * star u + p * t) * ht
  have hv (P : Ideal R) (hP : P.IsMaximal) (hpP : (p : R) ∈ P) : v ∉ P := by
    intro h
    have h₀ := (P.add_mem_iff_right (P.mul_mem_right (1 + t ^ 2) hpP)).mp h
    have hi := hP.isPrime
    by_cases h₁ : u ∈ P
    · exact (hu P hP hpP).mp h₁ ((hi.pow_mem_iff_mem 2 (by decide)).mp
        ((P.add_mem_iff_right (P.pow_mem_of_mem h₁ 2 (by decide))).mp h₀))
    · have h₂ : star u ∈ P := by by_contra hh; exact h₁ ((hu P hP hpP).mpr hh)
      exact h₁ ((hi.pow_mem_iff_mem 2 (by decide)).mp
        ((P.add_mem_iff_left (P.pow_mem_of_mem h₂ 2 (by decide))).mp h₀))
  have hv₀ : v ≠ 0 := by
    obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ hne
    exact fun he => hv P hP (Ideal.span_singleton_le_iff_mem P |>.mp h) (he.symm ▸ P.zero_mem)
  have hcop : IsCoprime (Ideal.span {(p : R)}) (Ideal.span {v}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hh
    obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ hh
    exact hv P hP ((Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp h).1)
      ((Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp h).2)
  let := hf v hv₀
  obtain ⟨m,hm,hd⟩ := coprime_scalar hp hcop
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hd
  refine ⟨w ^ 2 * b,m,hm,?_,?_⟩
  · have he : w * star w * b = (p * m : ℕ) := by rw [hw,mul_assoc,← hb,Nat.cast_mul]
    have hs : w * star w * star b = (p * m : ℕ) := by
      simpa [star_mul,mul_comm,mul_left_comm,mul_assoc] using congrArg star he
    calc
      _ = (w * star w * b) * (w * star w * star b) := by rw [star_mul,star_pow]; ring
      _ = _ := by rw [he,hs,sq]
  · intro P hP hpP
    have hb' : b ∉ P := fun h => Ideal.IsPrime.notMem_of_isCoprime_of_mem hm.cast hpP
      (hb.symm ▸ P.mul_mem_left v h)
    rw [hP.isPrime.mul_mem_iff_mem_or_mem,or_iff_left hb',hP.isPrime.pow_mem_iff_mem _ (by decide)]
    exact (P.add_mem_iff_right hpP).trans (hP.isPrime.pow_mem_iff_mem 2 (by decide))

end SharedLean.CM
