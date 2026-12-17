import ColmezArithmetic.RankPositioned

/-!
# Building a filling frame from the rational Gram matrix and finite point

The shift in the finite part is exactly the compact scalar embedded
into the middle block. The real comparison preserves the normalized
measure for the chosen unitary sign frame.
-/
noncomputable section
open New New.Filling NumberField MeasureTheory
open scoped Classical

namespace Colmez.RankFilling.Positioned

variable {E : Type} {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [Field E] [CMType E]
    {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε} {η : Gf E 𝔰.κ}
    (X : Positioned S V η)

theorem real_rat [DiscreteSeries.UnitarySignFrame 𝔰 ε] (γ : S.G E) (x : GInf E ε) :
    X.realHomeomorph ((X.ratEquiv γ).val.1 * x) =
      S.ratToInf γ * X.realHomeomorph x := by
  have h := X.realHomeomorph_mul (X.ratEquiv γ).val (x,1)
  rw [X.adelicEquiv_ratEquiv] at h
  exact h

theorem finite_rat (γ : S.G E) :
    S.inclHFin η * X.finiteEquiv (X.ratEquiv γ).val.2 * (S.inclHFin η)⁻¹ =
      S.ratToFin γ := by
  rw [X.finiteEquiv_eq_conj_adelicToFin, X.adelicEquiv_ratEquiv,
    ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
  rfl

theorem reduces (k : stdLevel E 𝔰.BesselIndex) :
    relabel S (Equiv.refl _) (S.reduction ⟨X.finiteEquiv k.val,
      X.finiteEquiv_mem_latticeStabilizer_iff.mpr k.prop⟩) =
      stdLevel.reduceFamily (place S) k := by
  let r := S.reduction ⟨X.finiteEquiv k.val,X.finiteEquiv_mem_latticeStabilizer_iff.mpr k.prop⟩
  have hh := (X.reduction_finiteEquiv_iff k.val r).mp
    ⟨X.finiteEquiv_mem_latticeStabilizer_iff.mpr k.prop,rfl⟩
  obtain ⟨_,he⟩ := hh
  exact he.symm

def frame [DiscreteSeries.UnitarySignFrame 𝔰 ε] (X : Positioned S V η) :
    Frame S V (Equiv.refl _) where
  real := X.realHomeomorph.toMeasurableEquiv
  measure := X.measurePreserving_realHomeomorph
  rat := X.ratEquiv
  finite := X.finiteEquiv
  shift := S.inclHFin η
  real_mul := X.real_rat
  finite_rat := X.finite_rat
  integral _ := X.finiteEquiv_mem_latticeStabilizer_iff
  reduces := X.reduces

end Colmez.RankFilling.Positioned
