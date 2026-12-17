import ColmezArithmetic.BostScalar
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Extracting an auxiliary bounded scale by finite Fourier inversion
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Space NumberField Real
open scoped Classical Pointwise

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The level cost is twice the dimension times the logarithm of the
integer period multiple. Fourier extraction can start with any nonzero
section of this level. -/
theorem boundedScale_of_section {m : ℕ} (hm : m ≠ 0)
    {F : 𝒮 (stdSpace E Unit)} (hF : F ≠ 0)
    (ht : IsThetaFunction (star (m : E) • idealLattice E Unit) (entireTheta F))
    (hi : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E), ‖ιₚ (F (finVec x))‖ ≤ 1)
    {H : ℝ} (ha : ∀ (ρ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E), ‖ρ (F (finVec x))‖ ≤ exp H) :
    BoundedScale E (2 * Fintype.card (InfinitePlace E) * log m + H) := by
  obtain ⟨c,hc,hc₁,hc₂⟩ := New.Parameters.exists_smul_vacElem_integral_and_bounded
    (δ := (m : E)) (N := m^2) (by rw [map_natCast]; exact natCast_mem (Ô E) _)
    (pow_ne_zero _ hm) (by simp [sq]) hF ht hi ha
  refine ⟨c,hc,hc₁,fun ρ x => (hc₂ ρ x).trans_eq ?_⟩
  rw [exp_add,Fintype.card_prod,Fintype.card_unit,mul_one,Nat.cast_pow,Nat.cast_pow,
    ← pow_mul,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,exp_nat_mul,
    exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]

theorem BoundedScale.mono {G H : ℝ} (h : BoundedScale E G) (he : G ≤ H) : BoundedScale E H := by
  obtain ⟨c,hc,hi,ha⟩ := h
  exact ⟨c,hc,hi,fun ρ x => (ha ρ x).trans (exp_le_exp.mpr he)⟩

end Colmez.Vacuum
