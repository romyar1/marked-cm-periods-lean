import SharedLean.CM.IdealDual
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Trace rows and multiplication columns on two fractional lattices

Choose an integral generating vector for each period ideal and for the
relative different at every prime over p at once. Their dual vectors give
a row and a column whose product generates the relative codifferent there.
-/
noncomputable section
open NumberField SharedLean.CM FractionalIdeal
open scoped Classical nonZeroDivisors
namespace Colmez.TraceColumn
variable {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B]

private theorem local_pair {I : Ideal (𝓞 E)} (hi : I ≠ ⊥) (p : ℕ) (hp : p.Prime) :
    ∃ (x : 𝓞 E) (y : E) (m : ℤ), x ∈ I ∧ y ∈ (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹ ∧
      y * (x : E) = (m : E) ∧ ¬ (p : ℤ) ∣ m := by
  obtain ⟨u,x,m,_,hm,he⟩ := exists_ideal_evaluation hi hp
  refine ⟨x,dual_scalar E hi u,m,x.prop,?_,?_,hm⟩
  · rw [mem_inv_iff (coeIdeal_ne_zero.mpr hi)]
    intro a ha
    exact dual_scalar_mem hi u 1 (by rw [mul_one]; exact ha)
  · rw [show dual_scalar E hi u * ((x : 𝓞 E) : E) =
        algebraMap (𝓞 E) E (u x) from dual_scalar_eval hi u x,he,map_intCast]

variable [Algebra E B]
local notation "Fr" => FractionalIdeal (𝓞 B)⁰ B
local notation "D" => differentIdeal (𝓞 E) (𝓞 B)

theorem trace_integral {z : B} (hz : z ∈ (D : Fr)⁻¹) {x : B} (hx : x ∈ (1 : Fr)) :
    ∃ u : 𝓞 E, (u : E) = Algebra.trace E B (z * x) := by
  rw [coeIdeal_differentIdeal (𝓞 E) E B,inv_inv] at hz
  exact (mem_dual (A := 𝓞 E) (K := E) one_ne_zero).mp hz x hx

/-- The last equality certifies generation of the codifferent at all places over p. -/
def Generator (E : Type) [Field E] [NumberField E] [Algebra E B] (p : ℕ) (γ : B) : Prop :=
  γ ∈ (differentIdeal (𝓞 E) (𝓞 B) : Fr)⁻¹ ∧
    ∃ (d : 𝓞 B) (a : ℤ), d ∈ differentIdeal (𝓞 E) (𝓞 B) ∧
      γ * (d : B) = (a : B) ∧ ¬ (p : ℤ) ∣ a

theorem Generator.ne_zero {p : ℕ} {γ : B} (h : Generator E p γ) : γ ≠ 0 := by
  obtain ⟨_,d,a,_,e,ha⟩ := h
  have hn : a ≠ 0 := fun he => ha (he ▸ dvd_zero _)
  exact left_ne_zero_of_mul (e ▸ Int.cast_ne_zero.mpr hn : γ * (d : B) ≠ 0)

theorem field_pair {I : Ideal (𝓞 E)} (hi : I ≠ ⊥) {J : Ideal (𝓞 B)} (hj : J ≠ ⊥)
    (p : ℕ) (hp : p.Prime) :
    ∃ α β : B,
      (∀ x ∈ (J : Fr), Algebra.trace E B (α * x) ∈ (I : FractionalIdeal (𝓞 E)⁰ E)) ∧
      (∀ y ∈ (I : FractionalIdeal (𝓞 E)⁰ E), β * algebraMap E B y ∈ (J : Fr)) ∧
      Generator E p (α * β) := by
  obtain ⟨x,u,a,hx,hu,hxu,ha⟩ := local_pair hi p hp
  obtain ⟨y,v,b,hy,hv,hyv,hb⟩ := local_pair hj p hp
  obtain ⟨d,w,c,hd,hw,hdw,hc⟩ := local_pair (show D ≠ ⊥ from differentIdeal_ne_bot) p hp
  let α := algebraMap E B (x : E) * (w * v)
  let β := (y : B) * algebraMap E B u
  refine ⟨α,β,?_,?_,?_⟩
  · intro t ht
    have hvt := (mem_inv_iff (coeIdeal_ne_zero.mpr hj)).mp hv t ht
    obtain ⟨z,hz⟩ := trace_integral hw hvt
    have e : α * t = (x : E) • (w * (v * t)) := by
      simp only [α,Algebra.smul_def,mul_assoc]
    rw [e,map_smul,smul_eq_mul,← hz]
    exact (mem_coeIdeal _).mpr ⟨x*z,I.mul_mem_right z hx,rfl⟩
  · intro t ht
    have hut := (mem_inv_iff (coeIdeal_ne_zero.mpr hi)).mp hu t ht
    obtain ⟨z,hz⟩ := (mem_one_iff _).mp hut
    rw [show β * algebraMap E B t = (y : B) * algebraMap E B (u * t) by
      rw [map_mul,← mul_assoc],← hz]
    exact (mem_coeIdeal _).mpr
      ⟨y * algebraMap (𝓞 E) (𝓞 B) z,J.mul_mem_right _ hy,by
        rw [map_mul,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 E) E B]⟩
  · have e : α * β = (a * b : ℤ) • w := by
      calc
        _ = algebraMap E B (u * (x : E)) * (v * (y : B)) * w := by
          dsimp only [α,β]
          rw [map_mul]
          ring
        _ = _ := by rw [hxu,hyv,map_intCast,zsmul_eq_mul,Int.cast_mul]
    refine ⟨?_,d,a*b*c,hd,?_,?_⟩
    · rw [e]
      exact (show Fr from (D : Fr)⁻¹).val.toAddSubgroup.zsmul_mem hw (a*b)
    · rw [e,zsmul_eq_mul,mul_assoc,hdw]
      push_cast
      rfl
    · have hprime := Nat.prime_iff_prime_int.mp hp
      exact fun he => (hprime.dvd_or_dvd he).elim
        (fun h => (hprime.dvd_or_dvd h).elim ha hb) hc

end Colmez.TraceColumn
