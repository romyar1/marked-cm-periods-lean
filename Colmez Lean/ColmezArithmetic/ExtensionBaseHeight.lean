import ColmezArithmetic.StageBaseFrame
import Lib.CM.Colmez.DegreeBaseChange

/-!
# Equality of heights before constructing an isogeny

The period data and the primitive cyclic Lie frame suffice to compare
the normalized height on the original chart with that of its pullback.
No isogeny over the original field is needed for this comparison.
-/
noncomputable section
open New New.Arakelov NumberField Module Real
open scoped Classical
namespace Colmez.HodgeChart
variable {E K L T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [Field L] [NumberField L] [Field T] [NumberField T] [Algebra L T] {n : ℕ}
  (C : HodgeChart L n) {D : HodgeChart L n}

def archLog (σ : L →+* ℂ) : ℝ :=
  log (C.κ σ ^ Fintype.card (Fin n) * Complex.normSq (Matrix.diagonal (C.t σ)).det)

theorem height_formula (h : C.Paired D)
    (hole : ∀ i, (Pi.single i 1 : Fin n → L) ∈ C.lattice) :
    C.height = (1 / 2) * ((∑ σ : L →+* ℂ, C.archLog σ) / finrank ℚ L) -
      log C.index / finrank ℚ L := by
  have ht := C.height_eq fun σ => by
    obtain ⟨e,_,Λ,_,_,he,_⟩ := h σ
    exact (isPeriodDatum_iff_exists_on _ _).mpr ⟨e,Λ,he⟩
  rw [ht,faltingsHeightInChart_eq_of_single_mem _ _ _ _ _ _ C.fg hole,sub_div,mul_div_assoc]
  rfl

theorem extend_archLog :
    (∑ σ : T →+* ℂ, (C.extend T).archLog σ) / (finrank ℚ T : ℝ) =
      (∑ σ : L →+* ℂ, C.archLog σ) / (finrank ℚ L : ℝ) := by
  have he : (finrank ℚ T : ℝ) = finrank L T * (finrank ℚ L : ℝ) := by
    rw [← Nat.cast_mul,mul_comm,Module.finrank_mul_finrank ℚ L T]
  have hn : (finrank L T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  change (∑ σ : T →+* ℂ, C.archLog (σ.comp (algebraMap L T))) / _ = _
  rw [sum_comp_algebraMap,he,mul_div_mul_left _ _ hn]

set_option maxHeartbeats 900000 in
theorem extend_height_of_paired [IsGalois ℚ K] {τ : Fin n → E →ₐ[ℚ] K}
    {ψ : K →ₐ[ℚ] L} (φ : L →ₐ[ℚ] T) (hφ : φ.toRingHom = algebraMap L T)
    (hτ : Function.Injective τ) (h : C.Paired D)
    (hf : CyclicFrame (fun i => ψ.comp (τ i)) C.lattice) :
    (C.extend T).height = C.height := by
  have hf' : CyclicFrame (fun i => (φ.comp ψ).comp (τ i)) (C.extend T).lattice :=
    C.extend_frame T hf φ hφ
  have he : log (C.extend T).index / finrank ℚ T = log C.index / finrank ℚ L := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    exact (log_index hτ (local_integral_labels _) hf').trans
      (log_index hτ (local_integral_labels _) hf).symm
  rw [(C.extend T).height_formula (C.extend_paired T h) (single_mem hf'),
    C.height_formula h (single_mem hf),he,C.extend_archLog]

end Colmez.HodgeChart
