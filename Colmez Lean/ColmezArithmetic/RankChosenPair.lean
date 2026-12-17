import ColmezArithmetic.RankChosenHalf
import ColmezArithmetic.SeparationSelection

/-!
# Simultaneous choice at the two auxiliary primes

The generator of norm p₀ p₁ chooses both families. Their place map
is injective, they are disjoint from their conjugates, and their
combined reduction detects divisibility by the full product.
-/
noncomputable section
open New NumberField
open scoped Classical

namespace Colmez.Scales.SplitLevels
open RankFilling

variable {F E : Type} [Field F] [NumberField F] [Field E] [CMType E]
    {C Q x : ℕ} (l : SplitLevels F E C Q x) {z : 𝓞 E}
    (hz : z * star z = ((l.p₀ * l.p₁ : ℕ) : 𝓞 E))

def auxiliaryPrime (i : Fin 2) : ℕ := if i = 0 then l.p₀ else l.p₁

theorem prime_zero : l.auxiliaryPrime 0 = l.p₀ := rfl
theorem prime_one : l.auxiliaryPrime 1 = l.p₁ := rfl

theorem prime_inj : Function.Injective l.auxiliaryPrime := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [auxiliaryPrime, l.first_lt_second.ne, l.first_lt_second.ne']

theorem prime_split (i : Fin 2) : SplitsCompletely E (l.auxiliaryPrime i) := by
  fin_cases i
  · exact l.first.stageSplit
  · exact l.second.stageSplit

theorem prime_ne_N (i : Fin 2) : (l.auxiliaryPrime i).Prime ∧ l.auxiliaryPrime i ≠ l.N := by
  fin_cases i
  · exact ⟨l.first.prime, (l.first_lt_second.trans l.second_lt_terminal).ne⟩
  · exact ⟨l.second.prime, l.second_lt_terminal.ne⟩

def halves (z : 𝓞 E) (i : Fin 2) := half (l.auxiliaryPrime i) z

theorem halves_q (i : Fin 2) : ∀ w ∈ l.halves z i, w.q = l.auxiliaryPrime i :=
  fun _ hw ↦ (l.prime_split i).q_eq hw.2

theorem halves_inj :
    Function.Injective (fun p : Σ i : Fin 2, l.halves z i ↦ p.2.val) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have h' : u.val = v.val := h
  have hi := l.halves_q i _ u.prop
  rw [h',l.halves_q j _ v.prop] at hi
  obtain rfl := l.prime_inj hi
  exact congrArg (Sigma.mk _) (Subtype.ext h')

include hz

theorem half_factor (i : Fin 2) :
    ∃ c : ℕ, z * star z = (l.auxiliaryPrime i : 𝓞 E) * c ∧ (l.auxiliaryPrime i).Coprime c := by
  have hc := (Nat.coprime_primes l.first.prime l.second.prime).mpr l.first_lt_second.ne
  rw [Nat.cast_mul] at hz
  fin_cases i
  · exact ⟨l.p₁,hz,hc⟩
  · exact ⟨l.p₀,hz.trans (mul_comm _ _),hc.symm⟩

theorem halves_equiv (i : Fin 2) : Nonempty (InfinitePlace E ≃ l.halves z i) := by
  obtain ⟨c,h,hc⟩ := l.half_factor hz i
  exact half_equiv (l.prime_ne_N i).1 (l.prime_split i) h hc

theorem halves_away {i j : Fin 2} {w : FinPlace E}
    (hw : w ∈ l.halves z i) : star w ∉ l.halves z j := by
  obtain ⟨c,h,hc⟩ := l.half_factor hz i
  exact fun h' ↦ half_away (l.prime_split i) h hc hw h'.1

theorem halves_dvd (r : Ô E) : ((l.p₀ * l.p₁ : ℕ) : Ô E) ∣ r ↔
    ∀ p : Σ i : Fin 2, l.halves z i, reduceAt p.2.val r = 0 ∧ reduceAt p.2.val (star r) = 0 := by
  have h (i : Fin 2) : (l.auxiliaryPrime i : Ô E) ∣ r ↔
      ∀ w : l.halves z i, reduceAt w.val r = 0 ∧ reduceAt w.val (star r) = 0 := by
    obtain ⟨c,he,hc⟩ := l.half_factor hz i
    exact half_dvd (l.prime_split i) he hc r
  rw [Nat.cast_mul]
  constructor
  · rintro hr ⟨i,w⟩
    refine (h i).mp (dvd_trans ?_ hr) w
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  · intro hr
    have hcop := (Nat.coprime_primes l.first.prime l.second.prime).mpr l.first_lt_second.ne
    exact hcop.cast.mul_dvd ((h 0).mpr (fun w ↦ hr ⟨0,w⟩)) ((h 1).mpr (fun w ↦ hr ⟨1,w⟩))

end Colmez.Scales.SplitLevels
