import Lib.Weil.DualPair.GaloisLawTo

/-!
# The cyclotomic multiplier of the finite additive character

The finite-intersection argument follows Axiom Math revision c578e9b1,
`New/Derivatives/Vacuum/IntrinsicWeilObstructions.lean`. We work over
the given number field directly and get invertibility by comparing
the multiplier of the inverse automorphism.
-/

noncomputable section
open New New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum
variable (E : Type) [Field E] [NumberField E] (σ : ℂ ≃+* ℂ)

private theorem exists_multiplier :
    ∃ a : Ô E, ∀ t : 𝔸f E, σ (ψf E t) = (ψf E (a.val * t) : ℂ) := by
  let C (t : 𝔸f E) : Set (𝔸f E) := {a | σ (ψf E t) = (ψf E (a * t) : ℂ)}
  have hc (t : 𝔸f E) : IsClosed (C t) :=
    isClosed_eq continuous_const
      (continuous_subtype_val.comp (continuous_ψf.comp (continuous_id.mul continuous_const)))
  have hfin (U : Finset (𝔸f E)) : ((Ô E : Set (𝔸f E)) ∩ ⋂ t ∈ U, C t).Nonempty := by
    obtain ⟨N,hN,hU⟩ := exists_forall_mul_mem_Ô fun t : U => (t : 𝔸f E)
    have : NeZero N := ⟨hN⟩
    have hζ := Complex.isPrimitiveRoot_exp N hN
    have hσ := hζ.map_of_injective σ.injective
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hσ.pow_eq_one
    refine ⟨(k : 𝔸f E), natCast_mem _ k, Set.mem_biInter fun t ht => ?_⟩
    have htN : (ψf E t : ℂ) ^ N = 1 := by
      have he : ψf E (N • t) = 1 := by
        rw [nsmul_eq_mul]
        exact ψf_eq_one_of_mem (hU ⟨t,ht⟩)
      rw [AddChar.map_nsmul_eq_pow] at he
      simpa [← Circle.coe_pow] using congrArg Subtype.val he
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one htN
    change σ (ψf E t) = (ψf E ((k : 𝔸f E) * t) : ℂ)
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow, ← hj, map_pow, ← hk,
      pow_right_comm]
  obtain ⟨a, ha, h⟩ := isCompact_Ô.inter_iInter_nonempty C hc hfin
  exact ⟨⟨a,ha⟩, Set.mem_iInter.mp h⟩

theorem exists_unit :
    ∃ a : (Ô E)ˣ, ∀ t : 𝔸f E, σ (ψf E t) = (ψf E (a.val.val * t) : ℂ) := by
  obtain ⟨a,ha⟩ := exists_multiplier E σ
  obtain ⟨b,hb⟩ := exists_multiplier E σ.symm
  have he : a * b = 1 := by
    apply Subtype.ext
    refine eq_of_forall_ψf_mul_eq fun t => Subtype.ext ?_
    change (ψf E (t * (a.val * b.val)) : ℂ) = (ψf E (t * 1) : ℂ)
    rw [mul_one, mul_comm t, mul_assoc, ← ha, ← hb, RingEquiv.apply_symm_apply]
  exact ⟨Units.mkOfMulEqOne a b he, ha⟩

def cyclotomic : (Ô E)ˣ := (exists_unit E σ).choose

theorem map_additive (t : 𝔸f E) :
    σ (ψf E t) = (ψf E ((cyclotomic E σ).val.val * t) : ℂ) :=
  (exists_unit E σ).choose_spec t

end Colmez.Vacuum
