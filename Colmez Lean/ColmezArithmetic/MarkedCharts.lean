import ColmezArithmetic.HodgeCharts
import ColmezArithmetic.ChartIndex

/-!
# From marked periods to the total height of an abelian scheme

We combine the two actual Lie-lattice indices and the Hodge pairing.
The model may be defined over any number field extending the Galois
splitting field. The period input is on individual lines.
-/
noncomputable section
open Finset NumberField SharedLean.CM New.Colmez Module
open scoped Classical Real
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
  [Field L] [NumberField L] {n : ℕ}
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)

theorem dualLabel_involution : Function.Involutive (dualLabel (E := E) (K := K)) :=
  fun τ => AlgHom.ext fun x => congrArg τ (IsCMField.complexConj_apply_apply E x)

theorem dual_total_range (τ : Fin n → X) (hτ : Function.Injective τ) :
    (total (Set.range fun i => dualLabel (τ i)) : G → ℂ) = total (Set.range τ) := by
  have hi : Function.Injective (fun i => dualLabel (τ i)) :=
    dualLabel_involution.injective.comp hτ
  have hr : dualLabel ⁻¹' (Set.range τ) = Set.range (fun i => dualLabel (τ i)) := by
    ext x
    constructor
    · rintro ⟨i, he⟩
      exact ⟨i, (congrArg dualLabel he).trans (dualLabel_involution x)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (dualLabel_involution _).symm⟩
  rw [total_enum hi rfl, total_enum hτ rfl, ← hr]
  exact sum_congr rfl fun i _ => (marked_preimage dualLabel (fun (_ : G) (_ : X) => rfl)
    (Set.range τ) (dualLabel (τ i))).trans (congrArg (fun x => (marked (Set.range τ) x : G → ℂ))
      (dualLabel_involution _))

namespace HodgeChart
variable {C D : HodgeChart L n}
  {τ : Fin n → E →ₐ[ℚ] K} {φ : K →ₐ[ℚ] L}

omit [IsCMField E] in
theorem single_mem (h : CyclicFrame (fun i => φ.comp (τ i)) C.lattice) (i : Fin n) :
    (Pi.single i 1 : Fin n → L) ∈ C.lattice :=
  (h.primitive i 1).mpr ⟨1, map_one _⟩

variable [IsGalois ℚ K]

omit [IsCMField E] in
theorem log_index (hτ : Function.Injective τ)
    (hm : IsLocallyMonogenic (fun i => integralLabel (φ.comp (τ i))))
    (h : CyclicFrame (fun i => φ.comp (τ i)) C.lattice) :
    (2 : ℂ) * ((Real.log C.index / finrank ℚ L : ℝ) : ℂ) =
      n * (Real.log (rootDiscr E) : ℂ) - conductor K (total (Set.range τ)) := by
  simpa only [Fintype.card_fin, index] using frame_index hτ φ hm C.fg h

omit [IsCMField E] [IsGalois ℚ K] in
theorem sum_parts (hτ : Function.Injective τ) {P : Functional (K ≃ₐ[ℚ] K)}
    (h : ∀ i, ComponentIdentity P (conductor K) (marked (Set.range τ) (τ i))
      (C.part D i) (rootDiscr E)) :
    (2 : ℂ) * ∑ i, (C.part D i : ℂ) =
      -2 * P (total (Set.range τ)) + n * (Real.log (2 * π) : ℂ) +
        n * (Real.log (rootDiscr E) : ℂ) - 2 * conductor K (total (Set.range τ)) := by
  unfold ComponentIdentity at h
  rw [total_enum hτ rfl, map_sum, map_sum, mul_sum]
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The total height relation in the metric of Colmez, deduced by
summing the individual component relations in compatible charts. -/
theorem colmez_height [NeZero n] (hτ : Function.Injective τ)
    (hm : ∀ e : Fin n → E →ₐ[ℚ] L, IsLocallyMonogenic (fun i => integralLabel (e i)))
    (hc : CyclicFrame (fun i => φ.comp (τ i)) C.lattice)
    (hd : CyclicFrame (fun i => φ.comp (dualLabel (τ i))) D.lattice)
    (hpair : C.Paired D) (he : D.height = C.height)
    {P : Functional (K ≃ₐ[ℚ] K)}
    (h : ∀ i, ComponentIdentity P (conductor K) (marked (Set.range τ) (τ i))
      (C.part D i) (rootDiscr E)) :
    ((C.height - n * Real.log (2 * π) / 2 : ℝ) : ℂ) =
      -P (total (Set.range τ)) - conductor K (total (Set.range τ)) / 2 := by
  have hi : Function.Injective (fun i => dualLabel (τ i)) :=
    dualLabel_involution.injective.comp hτ
  have h₁ := log_index hτ (hm _) hc
  have h₂ := log_index hi (hm _) hd
  rw [dual_total_range τ hτ] at h₂
  have h₃ := C.height_sub_sum D hpair he (single_mem hc) (single_mem hd)
  have h₄ := sum_parts hτ h
  have hd' : C.height - ∑ i, C.part D i =
      -(Real.log C.index / finrank ℚ L + Real.log D.index / finrank ℚ L) / 2 := by
    rw [h₃]
    ring
  have ht := congrArg Complex.ofReal hd'
  push_cast at h₁ h₂ ht ⊢
  linear_combination ht + h₄ / 2 - h₁ / 4 - h₂ / 4

end HodgeChart
end Colmez
