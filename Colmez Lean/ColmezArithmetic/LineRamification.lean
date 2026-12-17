import ColmezArithmetic.LinePrime
import SharedLean.CM.WeightedBreaks

/-!
# The one-dimensional Artin conductor at a ramified prime

The numerator is a sum of the orders of exactly the lower groups
on which the character is nontrivial. The proof includes the degree
zero cutoff and detects the support without any hypothesis of tameness.
-/
noncomputable section
open SharedLean.CM SharedLean.Artin Finset
open scoped Classical
namespace Colmez
variable {G R : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]
    (χ : G →* ℂ)

theorem sum_sub_line (H : Subgroup G) :
    ∑ i : H, (χ 1 - χ i.val) =
      ((if H ≤ χ.ker then 0 else Nat.card H : ℕ) : ℂ) := by
  have hs := character_sum (χ.comp H.subtype)
  have he : (∀ i : H, χ i.val = 1) ↔ H ≤ χ.ker :=
    ⟨fun h _ ha => h ⟨_,ha⟩, fun h i => h i.property⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, he] at hs
  rw [sum_sub_distrib, sum_const, card_univ, map_one, nsmul_eq_mul, mul_one, hs]
  split <;> simp [Nat.card_eq_fintype_card]

variable {P : Ideal R}

def conductorNumerator (P : Ideal R) : ℕ :=
  ∑ j ∈ range (ramificationCutoff G P),
    if lowerGroup G P j ≤ χ.ker then 0 else Nat.card (lowerGroup G P j)

theorem localArtin_line (P : Ideal R) :
    (Fintype.card (P.inertia G) : ℂ) * localArtin G P χ = (conductorNumerator χ P : ℂ) := by
  rw [localArtin, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel_left₀
    (by exact_mod_cast Fintype.card_ne_zero), conductorNumerator, Nat.cast_sum]
  exact sum_congr rfl fun _ _ => sum_sub_line χ _

variable [IsDedekindDomain R] [FaithfulSMul G R]

theorem conductorNumerator_eq_zero (hp : Prime P) :
    conductorNumerator χ P = 0 ↔ P.inertia G ≤ χ.ker := by
  constructor
  · intro he
    by_cases hn : ramificationCutoff G P = 0
    · have hb := lowerGroup_trivial (G := G) hp hn.le
      rw [lowerGroup_zero] at hb
      exact hb.le.trans bot_le
    have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he 0
      (mem_range.mpr (Nat.pos_of_ne_zero hn))
    rw [lowerGroup_zero] at h
    by_contra hi
    rw [ite_eq_right hi] at h
    exact Nat.card_pos.ne' h
  · intro he
    apply sum_eq_zero
    intro j _
    apply ite_eq_left
    exact fun _ hg => he (fun x => Ideal.pow_le_self (Nat.succ_ne_zero j) (hg x))

theorem localArtin_line_eq_zero (hp : Prime P) :
    localArtin G P χ = 0 ↔ P.inertia G ≤ χ.ker := by
  rw [← conductorNumerator_eq_zero χ hp, ← Nat.cast_eq_zero (R := ℂ), ← localArtin_line,
    mul_eq_zero, or_iff_right (by exact_mod_cast Fintype.card_ne_zero)]

theorem difference_numerator (hp : Prime P) :
    ∑ g : G, (1 - χ g) * (multiplicity P (conjugateDifference g R) : ℂ) =
      (conductorNumerator χ P : ℂ) := by
  rw [← localArtin_line, localArtin, LinearMap.coe_mk, AddHom.coe_mk,
    mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero),
    weighted_breaks hp (fun g => χ 1 - χ g) (sub_self _)]
  exact sum_congr rfl fun g _ => by rw [map_one, mul_comm]

end Colmez
