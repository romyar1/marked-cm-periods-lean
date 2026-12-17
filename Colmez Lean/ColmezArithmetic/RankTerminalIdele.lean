import ColmezArithmetic.RankGenerator
import Lib.ClassField.Places.Ideles

/-!
# The terminal norm generator as an integral finite idele

Complete splitting gives its valuation at each place. It is a unit
off the chosen half and a uniformizer on the chosen half.
-/

noncomputable section
open New NumberField Ideal Valued
open scoped Classical

namespace Colmez.RankFilling
variable {E : Type} [Field E] [CMType E] {p : ℕ} {z : 𝓞 E}
    (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p)

include hp hz in
theorem terminal_nonzero : (z : E) ≠ 0 := by
  have h : z ≠ 0 := left_ne_zero_of_mul (hz.trans_ne (Nat.cast_ne_zero.mpr hp.ne_zero))
  simpa using h

def terminalIdele (hp : p.Prime) (hz : z * star z = p) : (𝔸f E)ˣ :=
  principalIdele (Units.mk0 (z : E) (terminal_nonzero hp hz))

theorem terminal_integral : (terminalIdele hp hz).val ∈ Ô E := coe_mem_Ô z

theorem terminal_norm : (terminalIdele hp hz).val * star (terminalIdele hp hz).val = p := by
  simp [terminalIdele, ← map_mul, ← coe_star_ringOfIntegers, hz]

include hs

theorem terminal_valuation (w : FinPlace E) :
    v ((terminalIdele hp hz).val w) =
      if z ∈ w.asIdeal then WithZero.exp (-1) else 1 := by
  have hv : v ((terminalIdele hp hz).val w) = w.intValuation z :=
    v_algebraMap_eq_intValuation _
  rw [hv]
  split_ifs with hw
  · exact hs.intValuation_eq_of_mul_star (hz ▸ w.asIdeal.mul_mem_right (star z) hw)
      (a := z) (c := 1) (by simpa using hz) p.coprime_one_right hw
  · exact w.intValuation_eq_one_iff.mpr hw

theorem terminal_split (w : FinPlace E) : v ((terminalIdele hp hz).val w) = 1 ∨
    w.q = p ∧ v ((terminalIdele hp hz).val (star w)) = 1 := by
  by_cases hw : z ∈ w.asIdeal
  · refine .inr ⟨hs.q_eq (hz ▸ w.asIdeal.mul_mem_right (star z) hw),?_⟩
    have h := RankScalar.star_away hp hs hz ((RankScalar.places_iff hp hz).mpr hw)
    rw [terminal_valuation hp hs hz, ite_eq_right h]
  · exact .inl (by rw [terminal_valuation hp hs hz, ite_eq_right hw])

end Colmez.RankFilling
