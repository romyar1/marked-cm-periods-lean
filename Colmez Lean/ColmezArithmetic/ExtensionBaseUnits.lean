import ColmezArithmetic.Principalize
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lifting residue units after a finite extension

For a unit class a modulo c, choose n positive with a^n = 1 modulo c.
Coprimality gives x,y with a^n + cx a^(n-1) + c^n y = 1. An integral
root b of X^n + x X^(n-1) + y makes a - cb a unit. A single extension
works for every member of a finite family.
-/
noncomputable section
open NumberField Polynomial
open scoped Classical
namespace Colmez.UnitLift
section
variable {R : Type} [CommRing R] {a c x y b : R} {n : ℕ}

theorem unit_of_root (he : a ^ (n + 1) + c * x * a ^ n + c ^ (n + 1) * y = 1)
    (hb : b ^ (n + 1) + x * b ^ n + y = 0) : IsUnit (a - c * b) := by
  have hd : a - c * b ∣ a ^ (n + 1) - (c * b) ^ (n + 1) +
      c * x * (a ^ n - (c * b) ^ n) :=
    dvd_add (sub_dvd_pow_sub_pow ..) (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _)
  refine isUnit_of_dvd_one ?_
  convert hd using 1
  linear_combination -he + c ^ (n + 1) * hb

theorem coefficients [Ring.HasFiniteQuotients R] (hc : c ≠ 0) (ha : IsCoprime a c) :
    ∃ (n : ℕ) (x y : R), a ^ (n + 1) + c * x * a ^ n + c ^ (n + 1) * y = 1 := by
  let I := Ideal.span {c}
  have : Finite (R ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hc)
  let q := Ideal.Quotient.mk I
  have hu : IsUnit (q a) := by
    obtain ⟨r,s,he⟩ := ha
    have h0 : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)
    have h := congrArg q he
    rw [map_add,map_mul,map_mul,h0,mul_zero,add_zero,map_one] at h
    exact isUnit_of_dvd_one ⟨_,(mul_comm _ _).trans h |>.symm⟩
  have hn := orderOf_pos hu.unit
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpow : q a ^ (n + 1) = 1 := by
    rw [show n + 1 = orderOf hu.unit from en.symm]
    exact congrArg Units.val (pow_orderOf_eq_one hu.unit)
  have hd : c ∣ 1 - a ^ (n + 1) := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change q (1 - a ^ (n + 1)) = 0
    rw [map_sub,map_one,map_pow,hpow,sub_self]
  obtain ⟨t,ht⟩ := hd
  obtain ⟨r,s,he⟩ := ha.pow (m := n) (n := n)
  refine ⟨n,t*r,t*s,?_⟩
  linear_combination -ht + c * t * he

end

section
variable {L : Type} [Field L] [NumberField L]

omit [NumberField L] in
theorem integral_root (W : Type) [Field W] [IsAlgClosed W]
    [Algebra (𝓞 L) W] [FaithfulSMul (𝓞 L) W] (n : ℕ) (x y : 𝓞 L) :
    ∃ b : W, IsIntegral ℤ b ∧
      b ^ (n + 1) + algebraMap (𝓞 L) W x * b ^ n + algebraMap (𝓞 L) W y = 0 := by
  let Q := C x * X ^ n + C y
  have hq : Q.natDegree ≤ n := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow n)) (by simp))
  have hd : Q.degree < ↑(n+1) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
  let P := X ^ (n+1) + Q
  have hm : P.Monic := monic_X_pow_add hd
  have hp : P.degree ≠ 0 := by
    rw [show P = _ from rfl,degree_add_eq_left_of_degree_lt (by simpa using hd),degree_X_pow]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (Nat.succ_pos n))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_aeval_eq_zero W P hp
  have hi : IsIntegral (𝓞 L) b := ⟨P,hm,hb⟩
  refine ⟨b,isIntegral_trans (R := ℤ) b hi,?_⟩
  simpa only [P,Q,map_add,map_pow,map_mul,aeval_X,aeval_C,add_assoc] using hb

set_option maxHeartbeats 900000 in
theorem simultaneous {ι : Type} [Finite ι] (c : 𝓞 L) (hc : c ≠ 0) (a : ι → 𝓞 L)
    (ha : ∀ i, IsCoprime (a i) c) :
    ∃ (T : Type) (_ : Field T) (_ : NumberField T) (_ : Algebra L T) (u : ι → 𝓞 T),
      (∀ i, IsUnit (u i)) ∧
      ∀ i, algebraMap (𝓞 L) (𝓞 T) c ∣ algebraMap (𝓞 L) (𝓞 T) (a i) - u i := by
  let W := AlgebraicClosure L
  have : FaithfulSMul (𝓞 L) W := (faithfulSMul_iff_algebraMap_injective (𝓞 L) W).mpr
    ((algebraMap L W).injective.comp RingOfIntegers.coe_injective)
  choose n x y he using fun i => coefficients hc (ha i)
  choose b hb hr using fun i => integral_root W (n i) (x i) (y i)
  let T := IntermediateField.adjoin L (Set.range b)
  have : FiniteDimensional L T := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (hb i).tower_top)
  have : NumberField T := NumberField.of_module_finite L T
  let z : ι → 𝓞 T := fun i =>
    ⟨⟨b i,IntermediateField.subset_adjoin L _ ⟨i,rfl⟩⟩,
      IsIntegral.tower_bot (algebraMap T W).injective (hb i)⟩
  let f := algebraMap (𝓞 L) (𝓞 T)
  refine ⟨T,inferInstance,inferInstance,inferInstance,fun i => f (a i) - f c * z i,
    fun i => ?_,fun i => ⟨z i,sub_sub_cancel _ _⟩⟩
  have hi := congrArg f (he i)
  simp only [map_add,map_mul,map_pow,map_one] at hi
  apply unit_of_root hi
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact hr i

end
end Colmez.UnitLift
