import ColmezArithmetic.GoodCommonComparison
import ColmezArithmetic.GoodTerminalPrimitive

/-!
# The cleared primitive jet after dropping its singleton column
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Space Colmez.Vacuum Colmez.Terminal NumberField MvPowerSeries
open scoped Classical

variable {E : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime]

def primitiveJet (β : 𝓞 E) (s : InfinitePlace E → ℂ) (c : ℂ) (z : 𝔸f E) :=
  MvPowerSeries.rename Prod.fst ((stdSpace E Unit).jetSeriesPi
    (fun i => Φ i (β : E) * s i) (primitive E c z))

theorem primitive_expansion (β : 𝓞 E) (s : InfinitePlace E → ℂ) (c : ℂ)
    {z : 𝔸f E} (hz : (fun _ : Unit => z) ∈ localPeriods Unit p
      (algebraMap E (𝔸f E) (star (β : E)))) :
    ∃ (γ : Unit → E) (d : ℕ), p.Coprime d ∧
      star (((d : 𝓞 E) * β : 𝓞 E) : E) • γ ∈ idealLattice E Unit ∧
      Taylor (rescale (fun _ => (d : ℂ)) (primitiveJet β s c z))
        (fun w => ratShift γ (sectionFn E c)
          (diagonal ((d : 𝓞 E) * β) (fun i => s i.1 * w i.1))) := by
  rw [← coe_star_ringOfIntegers] at hz
  obtain ⟨γ,d,hd,hγ,hf⟩ := primitive_cleared c (star β) hz
  rw [star_star] at hγ
  refine ⟨γ,d,hd,hγ,?_⟩
  have ht := ((jet_taylor (primitive_finite c z)
    (fun i => Φ i (β : E) * s i)).rename Prod.fst).scale (fun _ => (d : ℂ))
  rw [hf] at ht
  unfold primitiveJet
  convert ht using 1
  funext w
  apply congrArg (ratShift γ (sectionFn E c))
  funext j
  rw [diagonal_apply]
  simp
  ring


end Colmez.Local.FrameReading
