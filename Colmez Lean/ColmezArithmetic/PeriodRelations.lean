import ColmezArithmetic.PeriodEntry
import SharedLean.ScalarRelations

/-!
# Constructing the complex period functional from rational relations

The unrestricted assertion can be given purely in terms of the observed
logarithms and their rational-valued marked functions. It says that a
finite rational relation among those functions is also a relation on
the corresponding logarithms. We include the Tate period on the
constant function. Complex linearity and both orders of the comparison
are then theorems.
-/
noncomputable section
open SharedLean SharedLean.CM NumberField
open scoped Classical Real
namespace Colmez
local notation "Γ₀" => (Qbar ≃ₐ[ℚ] Qbar)

inductive PeriodEntry (ω : Qbar →ₐ[ℚ] ℂ) : ((Γ₀ → ℚ) × ℝ) → Prop where
  | tate : PeriodEntry ω (1,Real.log (2 * π))
  | mark {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      [Field E] [NumberField E] [IsCMField E]
      (j : K →ₐ[ℚ] Qbar) {S : EmbeddingType E} (B : CMModel (ω.comp j) S)
      (he : B.Eigenchart) (b : B.Betti) (hb : b.IsRational) (i : Fin B.n) :
      PeriodEntry ω (rationalMark j (splitType (ω.comp j) S) (B.τ i),b.markedLog i)

def PeriodRelations (ω : Qbar →ₐ[ℚ] ℂ) : Prop :=
  ScalarRelations.Respects (fun t : Subtype (PeriodEntry ω) => t.val.1)
    (fun t => (t.val.2 : ℂ))

variable {ω : Qbar →ₐ[ℚ] ℂ}

set_option maxHeartbeats 1300000 in
theorem PeriodRelations.exists_period (h : PeriodRelations ω) :
    ∃ P : AbsolutePeriod, P 1 = (Real.log (2 * π) : ℂ) ∧ PeriodRatios ω P := by
  obtain ⟨P,hP⟩ := ScalarRelations.extend _ _ h
  have hn : P 1 = (Real.log (2 * π) : ℂ) := by
    have hs := hP ⟨_,PeriodEntry.tate⟩
    simpa only [Pi.one_apply,map_one,Pi.one_def] using hs
  refine ⟨P,hn,?_⟩
  intro K _ _ _ E _ _ _ j S B he b hb i
  have hm : b.Symbol (periodOn P j) i 1 1 := by
    rw [b.symbol_markedLog]
    have hs := hP ⟨_,PeriodEntry.mark j B he b hb i⟩
    change P (fun g => algebraMap ℚ ℂ (rationalMark j (splitType (ω.comp j) S) (B.τ i) g)) =
      (b.markedLog i : ℂ) at hs
    rw [rationalMark_cast] at hs
    exact hs
  exact ⟨1,1,hm,b.opposite_of_normalized i (P := periodOn P j) hn hm⟩

set_option maxHeartbeats 1200000 in
theorem PeriodRatios.relations {P : AbsolutePeriod} (h : PeriodRatios ω P)
    (hn : P 1 = (Real.log (2 * π) : ℂ)) : PeriodRelations ω := by
  apply ScalarRelations.respects_of_linear _ _ P
  rintro ⟨t,ht⟩
  cases ht with
  | tate => simpa only [Pi.one_apply,map_one,Pi.one_def] using hn
  | mark j B he b hb i =>
    obtain ⟨x,y,hx,_⟩ := h j B he b hb i
    rw [b.symbol_markedLog] at hx
    dsimp only
    rw [rationalMark_cast]
    exact hx

end Colmez
