import ColmezArithmetic.MarkedStage
import ColmezArithmetic.SeparationAuxiliary

/-!
# The prescribed residue order at the auxiliary primes

At each chosen place we take a character of order q u₂ and raise it
to q. Its order is then u₂, and it is trivial on all q-th roots of
unity in the residue field.
-/

noncomputable section
open New NumberField MulChar
open scoped Classical
namespace Colmez.Scales

def auxOrder (C Q x : ℕ) : ℕ := (C * Q) ^ (s x + 6)

variable {C Q x : ℕ}

theorem auxOrder_sq (C Q x : ℕ) : auxOrder C Q x ^ 2 = levelModulus C Q x := by
  rw [auxOrder, levelModulus, ← pow_mul, mul_comm (s x + 6)]

theorem q_dvd_auxOrder (h₂ : 2 ∣ Q) (h₃ : 3 ∣ Q) (C x : ℕ) :
    q Q x ∣ auxOrder C Q x := by
  have h₆ : 2 * 3 ∣ Q :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h₂ h₃
  have hd := dvd_mul_left Q C
  have he := Nat.log_le_self 3 (s x)
  calc
    q Q x ∣ Q * (2 ^ s x * 3 ^ (s x + 5)) :=
      mul_dvd_mul dvd_rfl (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by omega)))
    _ = Q * ((2 * 3) ^ s x * 3 ^ 5) := by rw [pow_add, mul_pow, mul_assoc (2 ^ _)]
    _ ∣ C * Q * ((C * Q) ^ s x * (C * Q) ^ 5) :=
      mul_dvd_mul hd (mul_dvd_mul (pow_dvd_pow_of_dvd (h₆.trans hd) _)
        (pow_dvd_pow_of_dvd (h₃.trans hd) _))
    _ = auxOrder C Q x := by rw [← pow_add, ← pow_succ', auxOrder]

theorem auxOrder_large (hC : 0 < C) (hQ : 0 < Q) (h₂ : 2 ∣ Q) (h₃ : 3 ∣ Q) (x : ℕ) :
    8 * m x < auxOrder C Q x := by
  have hq : 8 * m x < T x := by
    rw [T, m_pow, mul_comm 8]
    have h₁ := Nat.le_self_pow (by decide : 22 ≠ 0) (m x)
    have h₂ : 8 < 3 ^ (Nat.log 3 (s x) + 5) :=
      (by decide : 8 < 3 ^ 5).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_lt_mul_of_pos_left h₂ (m_pos x)).trans_le (Nat.mul_le_mul_right _ h₁)
  exact hq.trans_le ((Nat.le_mul_of_pos_left _ hQ).trans (Nat.le_of_dvd
    (by unfold auxOrder; positivity) (q_dvd_auxOrder h₂ h₃ C x)))

theorem auxOrder_dvd {p : ℕ} (h₂ : 2 ∣ Q) (h₃ : 3 ∣ Q)
    (hp : p.Prime) (he : p ≡ 1 [MOD levelModulus C Q x]) :
    q Q x * auxOrder C Q x ∣ p - 1 := by
  apply (mul_dvd_mul (q_dvd_auxOrder h₂ h₃ C x) (dvd_refl (auxOrder C Q x))).trans
  rw [← sq, auxOrder_sq]
  exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp he.symm

end Colmez.Scales

namespace Colmez
theorem local_character (k : Type) [Field k] [Fintype k]
    {q u : ℕ} (hq : 0 < q) (hu : 0 < u) (hd : q * u ∣ Fintype.card k - 1) :
    ∃ χ : MulChar k ℂ, orderOf χ = u ∧ ∀ z : k, z ^ q = 1 → χ z = 1 := by
  obtain ⟨χ, hχ⟩ := exists_mulChar_orderOf k hd
    (Complex.isPrimitiveRoot_exp _ (Nat.mul_pos hq hu).ne')
  refine ⟨χ ^ q, ?_, fun z hz => ?_⟩
  · rw [orderOf_pow' _ hq.ne', hχ, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ hq]
  · rw [pow_apply' _ hq.ne', ← map_pow, hz, map_one]

end Colmez
