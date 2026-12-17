import ColmezArithmetic.BostValues
import ColmezArithmetic.BostMean
import Lib.Weil.Construction.PrimitiveVacuum

/-!
# Bounding the transported coefficient by an auxiliary integral normalization
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Space NumberField Real
open scoped Classical

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- One scale with both integral finite readings and bounded complex conjugates.
It need not be primitive or descend to the coefficient field. -/
def BoundedScale (H : ℝ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E),
      ‖ιₚ (vacuumAt E d x)‖ ≤ 1) ∧
    ∀ (ρ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E), ‖ρ (vacuumAt E d x)‖ ≤ exp H

def UnitReadings (c : ℂ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ x : Unit → 𝔸f E, ‖ιₚ (vacuumAt E c x)‖ = 1

theorem integral_ratio {H : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hu : UnitReadings E c) (hb : BoundedScale E H) :
    ∃ r : ℂ, IsIntegral ℤ r ∧ r ≠ 0 ∧
      ∀ (ρ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E), ‖ρ (r * vacuumAt E c x)‖ ≤ exp H := by
  obtain ⟨d,hd,hi,ha⟩ := hb
  refine ⟨d / c,New.isIntegral_of_forall_padicPlace_norm_le_one ?_,div_ne_zero hd hc,?_⟩
  · intro p _ _
    exact Space.norm_div_le_one_of_primitive_at_place (E := E) hc (hu p) (hi p)
  · intro ρ x
    rw [vacuumAt,← mul_assoc,div_mul_cancel₀ _ hc]
    exact ha ρ x

namespace Tate
variable {E} {ρ : ℂ ≃+* ℂ} {T : Tate E ρ} {h : UnitCertificate E}
    {s t : InfinitePlace E → ℂ} {b c : ℂ}

theorem Germ.norm_comparison (hg : T.Germ h s t b c) {r : ℂ} {H : ℝ}
    (hr : ∀ x, ‖ρ (r * vacuumAt E b x)‖ ≤ exp H) :
    ‖ρ r * c‖ ≤ exp H := by
  let _ := T.weil h
  refine norm_le_of_vacuumAt (Fibre E ρ) (exp_nonneg _) fun x => ?_
  have he : vacuumAt (Fibre E ρ) (ρ r * c) x = ρ r * vacuumAt (Fibre E ρ) c x := by
    rw [vacuumAt,vacuumAt,mul_assoc]
  rw [he,← hg.value x,← map_mul]
  exact hr x

theorem Germ.log_bound (hg : T.Germ h s t b c) {r : ℂ} (hr : r ≠ 0) (hc : c ≠ 0) {H : ℝ}
    (ha : ∀ x, ‖ρ (r * vacuumAt E b x)‖ ≤ exp H) :
    log ‖ρ r‖ + log ‖c‖ ≤ H := by
  have hr' := (map_ne_zero ρ).mpr hr
  have hl := log_le_log (norm_pos_iff.mpr (mul_ne_zero hr' hc)) (hg.norm_comparison ha)
  rwa [log_exp,norm_mul,log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hc)] at hl

end Tate

end Colmez.Vacuum
