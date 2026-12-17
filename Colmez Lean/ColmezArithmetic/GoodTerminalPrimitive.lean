import ColmezArithmetic.GoodTerminalClear
import ColmezArithmetic.SeparationVacuumHaar

/-!
# A cleared rational address for the literal rank-one vacuum
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Space Colmez.Vacuum Colmez.Terminal NumberField
open scoped Classical

variable {E : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime]

theorem primitive_finite (c : ℂ) (z : 𝔸f E) :
    primitive E c z ∈ (stdSpace E Unit).finitePart :=
  rho_finVec_mem_finitePart _ ((stdSpace E Unit).finitePart.smul_mem c
    (stdSpace E Unit).vacElem_mem_finitePart)

theorem primitive_cleared (c : ℂ) (δ : 𝓞 E) {z : 𝔸f E}
    (hz : (fun _ : Unit => z) ∈ localPeriods Unit p (algebraMap E (𝔸f E) (δ : E))) :
    ∃ (γ : Unit → E) (d : ℕ), p.Coprime d ∧
      (star (((d : 𝓞 E) * star δ : 𝓞 E) : E)) • γ ∈ idealLattice E Unit ∧
      entireTheta (primitive E c z) = ratShift γ (sectionFn E c) := by
  let V := stdSpace E Unit
  obtain ⟨γ,d,hg,hd,hγ⟩ := clear_translation (V.finitePart.smul_mem c V.vacElem_mem_finitePart) hz
  refine ⟨-γ,d,hd,?_,?_⟩
  · simpa [coe_star_ringOfIntegers,star_mul,mul_comm] using
      (idealLattice E Unit).neg_mem hγ
  · unfold primitive sectionFn
    rw [← hg,V.entireTheta_rho]


end Colmez.Local.FrameReading
