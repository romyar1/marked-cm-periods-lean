import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Lifting residue units and zero along the same powers
-/

noncomputable section
namespace Colmez.Local.Good

open New IsLocalRing Filter Topology

variable {p q : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}

theorem root_norm {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow,hζ,norm_one,one_pow]

theorem root_fixed (hq : 1 < q) (hζ : ζ ^ (q-1) = 1) : ζ ^ q = ζ := by
  calc
    _ = ζ ^ (q-1+1) := by rw [Nat.sub_add_cancel (by omega)]
    _ = ζ := by rw [pow_succ,hζ,one_mul]

theorem teich_limit (hd : p ∣ q) (hq : 1 < q) {x y : valRingCp p}
    (he : residue (valRingCp p) x = residue (valRingCp p) y)
    (hy : (y : ℂ_[p]) ^ (q-1) = 1) :
    Tendsto (fun n : ℕ => (x : ℂ_[p]) ^ (q ^ n)) atTop (𝓝 (y : ℂ_[p])) := by
  apply tendsto_pow_pow_of_residue_eq hd he (root_norm (Nat.sub_pos_of_lt hq) hy)
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,root_fixed hq hy]

theorem teich_zero_limit (hq : 1 < q) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (q ^ n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp (tendsto_pow_atTop_atTop_of_one_lt hq)

end Colmez.Local.Good
