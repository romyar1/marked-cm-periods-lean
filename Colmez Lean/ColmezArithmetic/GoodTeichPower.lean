import ColmezArithmetic.GoodCyclicFactors
import ColmezArithmetic.GoodOperators

/-!
# The local idempotent as a power of the Teichmüller action
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)

omit [IsGalois ℚ K] [Fintype I] in
theorem row_order_coprime : p.val.Coprime (p.val ^ s.rowHeight M B p ι e i - 1) := by
  apply p.property.coprime_iff_not_dvd.mpr
  intro hd
  have h := Nat.dvd_sub (dvd_pow_self p.val (s.rowHeight_pos M B p ι e i).ne') hd
  rw [Nat.sub_sub_self (Nat.one_le_of_lt (one_lt_pow₀ p.property.one_lt
    (s.rowHeight_pos M B p ι e i).ne'))] at h
  exact p.property.not_dvd_one h

omit [IsGalois ℚ K] in
theorem rowUnit_power {ζ : ℂ_[p.val]}
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)) :
    s.rowUnit M B p ι e i ζ ^ (p.val ^ s.rowHeight M B p ι e i - 1) =
      s.rowUnit M B p ι e i 1 := by
  funext q
  simp only [Pi.pow_apply,rowUnit]
  split
  · rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one]
  rw [zero_pow (s.unit_order_pos M B p ι e i).ne']

omit [IsGalois ℚ K] in
theorem rowUnit_period {ζ : ℂ_[p.val]}
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)) :
    s.rowUnit M B p ι e i ζ ^ (p.val ^ s.rowHeight M B p ι e i - 1 + 1) =
      s.rowUnit M B p ι e i ζ := by
  rw [pow_succ',s.rowUnit_power M B p ι e i hζ,s.rowUnit_projector]

omit [IsGalois ℚ K] in
theorem smooth_row_projector {T : Type} [Fintype T] {P : Parameters I T p.val} {ζ : ℂ_[p.val]}
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1))
    (hu : SmoothAction P (s.rowUnit M B p ι e i ζ)) :
    SmoothAction P (s.rowUnit M B p ι e i 1) := by
  rw [← s.rowUnit_power M B p ι e i hζ]
  exact hu.power _
end Colmez.ChosenBottom.Stage
