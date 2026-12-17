import ColmezArithmetic.RankGenerator
import ColmezArithmetic.SeparationAuxiliary
import Lib.ClassField.Avatar.HeckeBaseChange
import New.UpperBound.Seesaw.AdmissibleCombinations

/-!
# Terminal split places and the characters of the lower row

The same chosen factor of the split prime gives the principal idele
in the lattice and support arguments. Every lift character, after
rank twist and base change, is unramified at these places whenever
the auxiliary ideal is prime to the terminal prime.
-/

noncomputable section

open New New.Seesaw New.Space New.WeilData NumberField

namespace Colmez.RankScalar
variable {E : Type} [Field E] [CMType E] {p : ℕ} {z : 𝓞 E}

/-- The principal finite idele with the specified split support. -/
theorem split_terminal (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p) :
    ∃ π : (𝔸f E)ˣ, IsSplitSquarefree (places p z) (p : E) π := by
  have hzE : (z : E) * star (z : E) = p := by
    rw [← coe_star_ringOfIntegers]
    change ((z * star z : 𝓞 E) : E) = _
    simp [hz]
  have h0 : (z : E) ≠ 0 := left_ne_zero_of_mul
    (hzE.trans_ne (Nat.cast_ne_zero.mpr hp.ne_zero))
  let π := principalIdele (Units.mk0 (z : E) h0)
  refine ⟨π, ?_, fun w ↦ ?_, fun w hw h ↦ star_away hp hs hz hw ((places_iff hp hz).mp h)⟩
  · simp [π, ← map_mul, hzE]
  · have hv : Valued.v (π.val w) = w.intValuation z := v_algebraMap_eq_intValuation _
    rw [hv]
    split_ifs with hw
    · have h := (places_iff hp hz).mp hw
      exact hs.intValuation_eq_of_mul_star (hz ▸ w.asIdeal.mul_mem_right (star z) h)
        (a := z) (c := 1) (by simpa using hz) p.coprime_one_right h
    · simpa [places_iff hp hz] using hw

theorem rank_unramified [WeilData E] {𝔪 : Modulus E} {M : ℕ} (u : Auxiliary 𝔪 M)
    (o H j : ℕ) (n : Type) [Fintype n] {w : FinPlace E}
    (hw : w ∉ 𝔪.places) (hw' : star w ∉ 𝔪.places) :
    CharUnramifiedAt (rankTwist (u.μ o H j) n).baseChange.finPart w :=
  (u.left_weight o H j (Fintype.card n)).charUnramifiedAt
    (u.off_pow j w hw) (u.off_pow j (star w) hw')

end Colmez.RankScalar
