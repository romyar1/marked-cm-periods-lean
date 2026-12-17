import ColmezArithmetic.LineOrbit
import SharedLean.Artin.PrimeTower

/-!
# One Euler coefficient over one prime of the fixed field

The relative decomposition and inertia multiplicities cancel exactly.
Each prime contributes its own absolute residue degree times the
appropriate power of its local character value.
-/
noncomputable section
open Finset NumberField SharedLean.Artin SharedLean.CM IsDedekindDomain
open scoped Classical Pointwise
namespace Colmez

theorem isClass_line {G : Type*} [Group G] (χ : G →* ℂ) : IsClass (χ : G → ℂ) := by
  intro x y
  rw [map_mul, map_mul, mul_comm (χ x), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsGalois F K] {p n : ℕ}
  {w : Ideal (𝓞 F)} {W : Ideal (𝓞 K)}
local notation "A" => (K ≃ₐ[F] K)

def primeTerm (w : Ideal (𝓞 F)) (z : ℂ) (n : ℕ) : ℂ :=
  (w.inertiaDeg ℤ : ℂ) * if w.inertiaDeg ℤ ∣ n then z ^ (n / w.inertiaDeg ℤ) else 0

theorem sum_relative_prime (hp : p.Prime) (hn : n ≠ 0) [w.IsPrime]
    [w.LiesOver (Ideal.span {(p : ℤ)})] [W.IsPrime] [W.LiesOver w]
    {g : A} (hg : IsArithFrobAt (𝓞 F) g W) (χ : A →* ℂ) :
    (∑ Q ∈ primesOverFinset w (𝓞 K), (Q.inertiaDeg ℤ : ℂ) * powerSum Q (p ^ n) χ) =
      (Nat.card A : ℂ) * primeTerm w (localValue W χ g) n := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hb : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have hw := Ideal.ne_bot_of_liesOver_of_ne_bot hb w
  have := (inferInstance : w.IsPrime).isMaximal hw
  have := Ring.HasFiniteQuotients.finiteQuotient hw
  have hd : (primesOverFinset w (𝓞 K)).card * Fintype.card (W.inertia A) *
      W.inertiaDeg (𝓞 F) = Nat.card A := by
    rw [← Set.ncard_coe_finset, coe_primesOverFinset hw, ← Nat.card_eq_fintype_card,
      Ideal.ncard_primesOver_mul_card_inertia_mul_finrank]
  calc
    _ = ∑ _Q ∈ primesOverFinset w (𝓞 K), (W.inertiaDeg ℤ : ℂ) * powerSum W (p ^ n) χ := by
      refine sum_congr rfl fun Q hQ => ?_
      obtain ⟨hP,ho⟩ := (mem_primesOverFinset_iff hw _).mp hQ
      obtain ⟨x,rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w W Q A
      rw [Ideal.inertiaDeg_smul, powerSum_smul χ (isClass_line χ)]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, relative_trace (w := w) hp hn hg,
        Ideal.inertiaDeg_tower w W, ← hd, primeTerm]
      push_cast
      ring

/-- A local value can be computed at any chosen extension prime
and any lift of arithmetic Frobenius there. -/
def LocalLine (χ : A →* ℂ) (w : Ideal (𝓞 F)) (z : ℂ) : Prop :=
  ∃ W : Ideal (𝓞 K), W.IsPrime ∧ W.LiesOver w ∧
    ∃ g : A, IsArithFrobAt (𝓞 F) g W ∧ z = localValue W χ g

theorem localLine_exists (χ : A →* ℂ) [w.IsPrime] (hw : w ≠ ⊥) :
    ∃ z, LocalLine χ w z := by
  have := (inferInstance : w.IsPrime).isMaximal hw
  obtain ⟨W,hW,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) w
  have := Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot hw W)
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) A W
  exact ⟨_,W,hW.isPrime,ho,g,hg,rfl⟩

end Colmez
