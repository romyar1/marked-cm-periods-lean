import Lib.ClassField.HeckeCharacter.TameModulus

/-!
# Lift characters and both harmonic families

The auxiliary character is independent of the index j. The two
harmonic families have the same tame part at every rank within their
family, and the exchange ratio has exact support at the modulus. All
rank equalities below hold without a restriction to the triangle.
-/

noncomputable section
open New NumberField New.WeilData New.AutChar Finset
open scoped Classical
namespace Colmez

variable {E : Type} [Field E] [CMType E]

/-- An unweighted character with large residue order at every chosen place. -/
structure Auxiliary (𝔪 : Modulus E) (m : ℕ) where
  χ : AutChar E
  ψ : (w : FinPlace E) → MulChar (ResField w) ℂ
  weight : χ.HasWeight 0 ψ
  off : ∀ w, w ∉ 𝔪.places → ψ w = 1
  large : ∀ w ∈ 𝔪.places, 8 * m < orderOf (ψ w)
  nonempty : Nonempty 𝔪.places

namespace Auxiliary
variable {𝔪 : Modulus E} {m : ℕ} (u : Auxiliary 𝔪 m)

theorem support {n : ℕ} (hn : 0 < n) (hm : n ≤ 8 * m) (w : FinPlace E) :
    (u.ψ ^ n) w ≠ 1 ↔ w ∈ 𝔪.places := by
  rw [Pi.pow_apply]
  constructor
  · intro h
    by_contra hw
    exact h (by rw [u.off w hw, one_pow])
  · intro hw he
    exact (u.large w hw).not_ge ((Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one he)).trans hm)

theorem off_pow (n : ℕ) (w : FinPlace E) (hw : w ∉ 𝔪.places) :
    (u.ψ ^ n) w = 1 := by rw [Pi.pow_apply, u.off w hw, one_pow]

variable [WeilData E]

def μ (o H j : ℕ) : AutChar E := upsilonU1 ^ (-(↑(o + (2 * j + 1) * H) : ℤ)) * u.χ ^ j

def left (o H j d : ℕ) : AutChar E := u.μ o H j * upsilonU1 ^ (d / 2)

def right (o H j d : ℕ) : AutChar E := (u.left o H j d)⁻¹ * upsilonU1 ^ d

def ratio (o H j h : ℕ) : AutChar E := (u.μ o H j / u.μ o H h)⁻¹

theorem μ_weight (o H j : ℕ) :
    (u.μ o H j).HasWeight (fun _ => -(↑(o + (2 * j + 1) * H) : ℤ)) (u.ψ ^ j) := by
  have h : (u.χ ^ j).HasWeight 0 (u.ψ ^ j) := by
    simpa using u.weight.zpow (j : ℤ)
  simpa only [μ, add_zero, one_mul] using
    (hasWeight_upsilonU1_zpow (E := E) (-(↑(o + (2 * j + 1) * H) : ℤ))).mul h

theorem left_weight (o H j d : ℕ) :
    (u.left o H j d).HasWeight
      (fun _ => (↑(d / 2) : ℤ) - ↑(o + (2 * j + 1) * H)) (u.ψ ^ j) :=
  HasWeight.mul_upsilonU1_pow (h := u.μ_weight o H j) _

theorem right_weight (o H j d : ℕ) :
    (u.right o H j d).HasWeight
      (fun _ => (d : ℤ) - ((↑(d / 2) : ℤ) - ↑(o + (2 * j + 1) * H))) (u.ψ ^ j)⁻¹ :=
  HasWeight.mul_upsilonU1_pow (h := (u.left_weight o H j d).inv) _

theorem ratio_weight (o H h n : ℕ) :
    (u.ratio o H (h + n) h).HasWeight (fun _ => (↑(n * (2 * H)) : ℤ)) (u.ψ ^ n)⁻¹ := by
  have h₁ := ((u.μ_weight o H (h + n)).mul (u.μ_weight o H h).inv).inv
  rw [pow_add, mul_comm (u.ψ ^ h), mul_inv_cancel_right] at h₁
  rw [ratio, div_eq_mul_inv]
  apply h₁.of_weight_eq
  funext v
  simp only [Pi.neg_apply, Pi.add_apply]
  push_cast
  ring

theorem tame_ratio (o H h : ℕ) {n : ℕ} (hn : 0 < n) (hm : n ≤ 8 * m) :
    Exchange.IsTameFor 𝔪 (u.ratio o H (h + n) h) (fun _ => (↑(n * (2 * H)) : ℤ))
      (𝔪.charOfTamePart (u.ψ ^ n)⁻¹) := by
  refine ⟨u.nonempty, _, u.ratio_weight o H h n, fun w => ?_, rfl⟩
  simpa using u.support hn hm w

theorem compatible (o H j h p q r : ℕ) (he : p + q = 2 * r) :
    u.left o H j p * u.right o H h q = (u.ratio o H j h)⁻¹ * upsilonU1 ^ r := by
  have hr : p / 2 + q = q / 2 + r := by omega
  rw [right, left, left, ratio, inv_inv, div_eq_mul_inv, mul_inv]
  calc
    _ = (u.μ o H j * (u.μ o H h)⁻¹) *
        ((upsilonU1 ^ (p / 2) * upsilonU1 ^ q) * (upsilonU1 ^ (q / 2))⁻¹) := by ac_rfl
    _ = _ := by rw [← pow_add, hr, pow_add, mul_comm (upsilonU1 ^ (q / 2) : AutChar E),
      mul_inv_cancel_right]

theorem rank_compatible (o H j h : ℕ) (p q n₁ n₂ : Type) [Fintype p] [Fintype q]
    [Fintype n₁] [Fintype n₂]
    (he : Fintype.card p + Fintype.card q = Fintype.card n₁ + Fintype.card n₂)
    (hev : Even (Fintype.card n₁ + Fintype.card n₂)) :
    u.left o H j (Fintype.card p) * u.right o H h (Fintype.card q) =
      rankTwist (u.ratio o H j h)⁻¹ (n₁ ⊕ n₂) := by
  rw [rankTwist, Fintype.card_sum]
  apply u.compatible
  obtain ⟨r, hr⟩ := hev
  omega

end Auxiliary
end Colmez
