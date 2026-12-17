import ColmezArithmetic.SeparationVacuumConjugate
import Colmez.ArchVacuum
import Lib.Weil.DualPair.GaloisLawTo

/-!
# From finite translates of a theta series to its coefficient and back
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Space NumberField Real
open scoped Classical

variable (E : Type) [Field E] [CMType E] [WeilData E]

def vacuumAt (c : ℂ) (x : Unit → 𝔸f E) : ℂ :=
  c * (stdSpace E Unit).vacElem (finVec x)

theorem norm_le_of_vacuumAt {c : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ‖vacuumAt E c x‖ ≤ M) : ‖c‖ ≤ M := by
  let V := stdSpace E Unit
  have h₀ : ∀ x : Unit → 𝔸f E, ‖(c • V.vacElem) (finVec x)‖ ≤ M := by
    simpa only [V,Space.smul_apply,vacuumAt,smul_eq_mul] using h
  have h₁ := V.norm_dataInner_self_le_of_finVec h₀
  apply le_of_sq_le_sq _ hM
  simpa [sq] using h₁

theorem exists_vacuumAt_ne {c : ℂ} (hc : c ≠ 0) :
    ∃ x, vacuumAt E c x ≠ 0 := by
  by_contra! he
  have hh := norm_le_of_vacuumAt E (c := c) (M := 0) le_rfl (fun x => by simp [he x])
  exact (norm_pos_iff.mpr hc).not_ge hh

theorem vacuumAt_le {a : ℝ} (ha : 0 < a)
    (hw : ∀ w : InfinitePlace E, a ≤ π * (Φ w (WeilData.j : E)).im)
    {c : ℂ} (hc : c ≠ 0) (x : Unit → 𝔸f E) :
    ‖vacuumAt E c x‖ ≤ exp (log ‖c‖ + Arch.packing (Fintype.card (InfinitePlace E)) a / 2) := by
  have h := Space.norm_omega_vac_sq_le (stdSpace E Unit) 1 (finVec x) ha hw
  rw [map_one,Fintype.card_unit,mul_one] at h
  change ‖(stdSpace E Unit).vacElem (finVec x)‖ ^ 2 ≤ _ at h
  have he := Arch.vacuum_sq 1 (Fintype.card (InfinitePlace E)) ha (log ‖c‖)
  rw [Arch.vacuum,Nat.cast_one,one_mul,exp_log (norm_pos_iff.mpr hc),pow_one] at he
  apply le_of_sq_le_sq _ (exp_nonneg _)
  rw [he,vacuumAt,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem primitive_constant (s : InfinitePlace E → ℂ) (c : ℂ) (x : Unit → 𝔸f E) :
    MvPowerSeries.constantCoeff ((stdSpace E Unit).jetSeriesPi s (primitive E c (x ()))) =
      vacuumAt E c x := by
  have hx : (fun _ : Unit => x ()) = x := by ext i; cases i; rfl
  simp [primitive,Space.constantCoeff_jetSeriesPi,rho_finVec_mem_finitePart,
    vacElem_mem_finitePart,hx,vacuumAt]

namespace Tate

variable {E} {ρ : ℂ ≃+* ℂ} {T : Tate E ρ} {h : UnitCertificate E}
    {s t : InfinitePlace E → ℂ} {b c : ℂ}

theorem Germ.value (hg : T.Germ h s t b c) (x : Unit → 𝔸f E) :
    let _ := T.weil h
    ρ (vacuumAt E b x) = vacuumAt (Fibre E ρ) c x := by
  let _ := T.weil h
  have he := hg (x ())
  have hc := congrArg MvPowerSeries.constantCoeff he
  rw [MvPowerSeries.constantCoeff_map,MvPowerSeries.constantCoeff_rename,
    primitive_constant E s b x,primitive_constant (Fibre E ρ) _ c x] at hc
  exact hc

end Tate

end Colmez.Vacuum
