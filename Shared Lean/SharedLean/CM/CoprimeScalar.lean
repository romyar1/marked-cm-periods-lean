import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.OrderOfElement

/-!
# A rational multiple prime to a prescribed prime

If an ideal of finite index is coprime to p, it contains a positive
rational integer prime to p. One can take p^k - 1 for a suitable k.
-/
namespace SharedLean.CM
variable {R : Type*} [CommRing R] {p : ℕ} {I : Ideal R}

theorem coprime_scalar [Finite (R ⧸ I)] (hp : p.Prime)
    (h : IsCoprime (Ideal.span {(p : R)}) I) :
    ∃ m : ℕ, p.Coprime m ∧ (m : R) ∈ I := by
  obtain ⟨a,ha,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp ha
  have hu : IsUnit (Ideal.Quotient.mk I (p : R)) := by
    have hm := congrArg (Ideal.Quotient.mk I) he
    rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] at hm
    exact isUnit_iff_exists_inv.mpr ⟨_,hm⟩
  let : Finite (R ⧸ I)ˣ := Finite.of_injective _ (Units.val_injective (α := R ⧸ I))
  obtain ⟨k,hk,hpow⟩ := (isOfFinOrder_iff_isUnit.mpr hu).exists_pow_eq_one
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
  refine ⟨p ^ k - 1,hp.coprime_iff_not_dvd.mpr ?_,?_⟩
  · intro hd
    have h₁ : p ∣ 1 := (Nat.dvd_sub_iff_right hpos (dvd_pow_self p hk.ne')).mp hd
    exact hp.not_dvd_one h₁
  · rw [Nat.cast_sub hpos,Nat.cast_one,Nat.cast_pow,← Ideal.Quotient.eq_zero_iff_mem,
      map_sub,map_pow,map_one,hpow,sub_self]

end SharedLean.CM
