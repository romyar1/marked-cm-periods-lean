import ColmezArithmetic.GoodReadingTaylor
import ColmezArithmetic.SeparationVacuumEndomorphism
import ColmezArithmetic.SeparationVacuumAscent

/-!
# The actual Taylor series of the translated vacuum after CM pullback
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Space Colmez.Vacuum NumberField MvPowerSeries
open scoped Classical

variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem jet_taylor {f : 𝒮 (stdSpace E Unit)}
    (hf : f ∈ (stdSpace E Unit).finitePart) (s : InfinitePlace E → ℂ) :
    Taylor ((stdSpace E Unit).jetSeriesPi s f)
      (fun w => entireTheta f (fun j => s j.1 * w j)) := by
  refine ⟨fun v => ?_,fun v => line_jet hf s v⟩
  have h : Differentiable ℂ (entireTheta f) :=
    differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hf)
  let g (t : ℂ) (j : InfinitePlace E × Unit) := s j.1 * (t * v j)
  have hg : Differentiable ℂ g := by
    unfold g
    fun_prop
  exact (h.comp hg).analyticAt 0

theorem cleared_jet_taylor (δ : 𝓞 E) (s : InfinitePlace E → ℂ) (d : ℕ)
    {f : 𝒮 (stdSpace E Unit)} (hf : f ∈ (stdSpace E Unit).finitePart) :
    Taylor (rescale (fun _ => (d : ℂ)) ((stdSpace E Unit).jetSeriesPi
      (fun i => Φ i (star (δ : E)) * s i) f))
      (fun w => entireTheta f (diagonal ((d : 𝓞 E) * star δ) (fun i => s i.1 * w i))) := by
  have h := (jet_taylor hf (fun i => Φ i (star (δ : E)) * s i)).scale (fun _ => (d : ℂ))
  convert h using 1
  funext w
  apply congrArg (entireTheta f)
  funext j
  rw [diagonal_apply]
  simp [coe_star_ringOfIntegers]
  ring


end Colmez.Local.FrameReading
