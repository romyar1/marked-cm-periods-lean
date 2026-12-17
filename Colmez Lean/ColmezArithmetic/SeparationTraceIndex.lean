import ColmezArithmetic.SeparationTraceIdeal
import ColmezArithmetic.SeparationTraceNorm
import SharedLean.CM.IdealNorm

/-!
# Norm certificates for local generators of the relative different

For a chosen denominator d, the norm of the different divides the norm
of d. The quotient divides the norm of the integer clearing the local
inverse, so this quotient remains prime to p in any field of definition.
-/
noncomputable section
open NumberField SharedLean.CM FractionalIdeal
open scoped Classical nonZeroDivisors
namespace Colmez.TraceColumn
variable {E B L : Type} [Field E] [NumberField E] [Field B] [NumberField B]
    [Field L] [NumberField L] {p : ℕ}

theorem norm_prime_to (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a)
    {x y : 𝓞 L} (hxy : x*y = (a : 𝓞 L)) :
    ¬ p ∣ (Algebra.norm ℤ x).natAbs := by
  intro h
  have h' : p ∣ (Algebra.norm ℤ (x*y)).natAbs := by
    rw [map_mul,Int.natAbs_mul]
    exact h.mul_right _
  rw [hxy,← Ideal.absNorm_span_singleton] at h'
  exact integer_ideal_prime_to hp ha h'

private theorem index_prime_to (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a)
    {d : 𝓞 L} {I : Ideal (𝓞 L)} (hd : d ≠ 0) (hdI : d ∈ I)
    (hI : Ideal.span {(a : 𝓞 L)} * I ≤ Ideal.span {d}) :
    ∃ m : ℕ, ¬p ∣ m ∧ |(Algebra.norm ℚ (d : L) : ℝ)| = (I.absNorm : ℝ) * (m : ℝ) := by
  have hi : I ≠ ⊥ := fun h => hd (Ideal.mem_bot.mp (h ▸ hdI))
  have hn : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  obtain ⟨m,hm⟩ := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hdI)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hI
  rw [hm,map_mul,mul_comm _ I.absNorm] at hdvd
  have hm' := Nat.dvd_of_mul_dvd_mul_left hn hdvd
  refine ⟨m,fun h => ?_,?_⟩
  · rw [Ideal.absNorm_span_singleton] at hm'
    exact norm_prime_to hp ha (mul_one (a : 𝓞 L)) (h.trans hm')
  · rw [← Nat.cast_mul,← hm,Ideal.absNorm_span_singleton,← Algebra.coe_norm_int,
      Rat.cast_intCast,Nat.cast_natAbs,Int.cast_abs]

private theorem inverse_contains {I : Ideal (𝓞 B)} (hI : I ≠ ⊥) {a : ℤ} {d : 𝓞 B} {γ : B}
    (hγ : γ ∈ (I : FractionalIdeal (𝓞 B)⁰ B)⁻¹) (e : γ * (d : B) = a) :
    Ideal.span {(a : 𝓞 B)} * I ≤ Ideal.span {d} := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  rw [mem_inv_iff (coeIdeal_ne_zero.mpr hI)] at hγ
  have hi := hγ (x : B) ((mem_coeIdeal _).mpr ⟨x,hx,rfl⟩)
  obtain ⟨y,hy⟩ := (mem_one_iff _).mp hi
  apply Ideal.mem_span_singleton.mpr
  refine ⟨y,?_⟩
  apply (IsFractionRing.injective (𝓞 B) B)
  rw [map_mul,map_intCast,map_mul,hy,← e]
  change γ * (d : B) * (x : B) = (d : B) * (γ * (x : B))
  ring

private theorem map_span_le {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : ℤ} {I : Ideal R} {d : R} (hI : Ideal.span {(a : R)} * I ≤ Ideal.span {d}) :
    Ideal.span {(a : S)} * Ideal.map φ I ≤ Ideal.span {φ d} := by
  have hm := Ideal.map_mono (f := φ) hI
  rwa [Ideal.map_mul,Ideal.map_span,Ideal.map_span,Set.image_singleton,
    Set.image_singleton,map_intCast] at hm

set_option maxHeartbeats 700000 in
private theorem map_index (τ : B →ₐ[ℚ] L) (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a)
    {I : Ideal (𝓞 B)} {d : 𝓞 B} (hd : d ∈ I) (hne : (d : B) ≠ 0)
    (hI : Ideal.span {(a : 𝓞 B)} * I ≤ Ideal.span {d}) :
    ∃ m : ℕ, ¬ p ∣ m ∧ |(Algebra.norm ℚ (τ (d : B)) : ℝ)| =
      ((Ideal.map (integralLabel τ) I).absNorm : ℝ) * (m : ℝ) := by
  let φ := integralLabel τ
  have hφ : (φ d : L) = τ (d : B) := rfl
  have hd' : φ d ≠ 0 := by
    intro hz
    have he : τ (d : B) = 0 := hφ.symm.trans (congrArg (fun z : 𝓞 L => (z : L)) hz)
    exact hne (τ.injective (he.trans (map_zero τ).symm))
  rw [← hφ]
  exact index_prime_to hp ha hd' (Ideal.mem_map_of_mem φ hd) (map_span_le φ hI)

variable [Algebra E B] {γ : B}
local notation "D" => differentIdeal (𝓞 E) (𝓞 B)

set_option maxHeartbeats 900000 in
theorem Generator.norm (h : Generator E p γ) (hp : p.Prime) (τ : B →ₐ[ℚ] L) :
    ∃ (d : 𝓞 B) (a : ℤ), d ∈ D ∧ γ * (d : B) = a ∧ ¬ (p : ℤ) ∣ a ∧
      ∃ m : ℕ, ¬ p ∣ m ∧ |(Algebra.norm ℚ (τ (d : B)) : ℝ)| =
        (((Ideal.map (integralLabel τ) D).absNorm : ℕ) : ℝ) * (m : ℝ) := by
  obtain ⟨hγ,d,a,hd,e,ha⟩ := h
  have hne : (d : B) ≠ 0 := by
    intro he
    rw [he,mul_zero] at e
    exact ha ((Int.cast_eq_zero.mp e.symm) ▸ dvd_zero _)
  exact ⟨d,a,hd,e,ha,map_index τ hp ha hd hne (inverse_contains differentIdeal_ne_bot hγ e)⟩

end Colmez.TraceColumn
