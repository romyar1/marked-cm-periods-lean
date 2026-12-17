import ColmezArithmetic.SymbolTheorem
import ColmezArithmetic.MarkedStage

/-!
# Height comparison at every mark of a changing field

A model at one stage need not descend to any previous stage. The
comparison for the original component works for all the labels over
the mark, in the common splitting field just constructed.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E}
    {τ : E →ₐ[ℚ] K} {F : Overfield ((ω.comp j).comp τ)}

namespace MarkedSplitting
variable (m : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp m.ι) (F.induce S))

omit [IsCMField E] in
theorem mark (ht : (ω.comp j).comp τ ∈ S.val) :
    ∃! i, B.τ i = m.ρ := by
  have hr : m.ρ ∈ Set.range B.τ := by
    rw [B.covers]
    change (ω.comp m.ι).comp m.ρ ∈ (F.induce S).val
    rwa [m.lift, F.induce_lift]
  obtain ⟨i, hi⟩ := hr
  exact ⟨i, hi, fun l hl => B.distinct (hl.trans hi.symm)⟩

variable [IsGalois ℚ K]

omit [IsCMField E] in
theorem component (ht : (ω.comp j).comp τ ∈ S.val) {P : AbsolutePeriod}
    {i : Fin B.n} (hi : (B.τ i).comp F.incl = m.incl.comp τ)
    (hb : B.HasSymbol (periodOn P m.ι) i) :
    ComponentIdentity (periodOn P j) (conductor K) (marked (splitType (ω.comp j) S) τ)
      (B.C.part B.D i) (rootDiscr F.L) := by
  have hc := B.component_of_symbol hb
  have he : (marked (splitType (ω.comp m.ι) (F.induce S)) (B.τ i) :
      (m.M ≃ₐ[ℚ] m.M) → ℂ) = marked (splitType (ω.comp m.ι) S) (m.incl.comp τ) := by
    rw [← hi]
    exact marked_preimage (fun ρ : F.L →ₐ[ℚ] m.M => ρ.comp F.incl)
      (fun _ _ => rfl) (splitType (ω.comp m.ι) S) (B.τ i)
  have he' : (ω.comp m.ι).comp m.incl = ω.comp j := congrArg ω.comp m.compatible
  have ht' : ((ω.comp m.ι).comp m.incl).comp τ ∈ S.val := by rwa [he']
  unfold ComponentIdentity at hc ⊢
  rw [he, period_inflation, conductor_inflation _ _ _ _ ht', he', m.compatible] at hc
  exact hc

/-- The shift depends only on the two root discriminants. -/
theorem height_change {P : AbsolutePeriod} (A : CMModel (ω.comp j) S)
    {k : Fin A.n} (hk : A.τ k = τ) (ha : A.HasSymbol (periodOn P j) k)
    {i : Fin B.n} (hi : (B.τ i).comp F.incl = m.incl.comp τ)
    (hb : B.HasSymbol (periodOn P m.ι) i) :
    2 * B.C.part B.D i - 2 * A.C.part A.D k = Real.log (rootDiscr F.L / rootDiscr E) := by
  have ht := A.mark k
  have hc := A.component_of_symbol ha
  rw [hk] at hc ht
  have hd := m.component B ht hi hb
  unfold ComponentIdentity at hc hd
  rw [Real.log_div (SharedLean.CM.rootDiscr_pos F.L).ne' (SharedLean.CM.rootDiscr_pos E).ne']
  apply Complex.ofReal_injective
  push_cast
  linear_combination hd - hc

end MarkedSplitting

/-- Move a single evaluated window through the exact change of
component. Its field, columns, lattice and loss allowances are unchanged. -/
def EvaluatedWindow.changeField {H H' d d' : ℝ} {β : ℕ → ℕ → ℝ} {Q n x : ℕ} {C : ℝ}
    (u : EvaluatedWindow H' d' β Q n x C) (hd : 0 < d) (hd' : 0 < d')
    (he : 2 * H' - 2 * H = Real.log (d' / d)) : EvaluatedWindow H d β Q n x C := by
  have h : 2 * H' + Real.log (u.w.rd / d') = 2 * H + Real.log (u.w.rd / d) := by
    rw [Real.log_div hd'.ne' hd.ne'] at he
    rw [Real.log_div u.rd_pos.ne' hd'.ne', Real.log_div u.rd_pos.ne' hd.ne']
    linarith
  exact { u with complexBound := by rw [← h]; exact u.complexBound }

end Colmez
