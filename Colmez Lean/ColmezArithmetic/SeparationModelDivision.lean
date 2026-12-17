import ColmezArithmetic.SeparationModelPoints

/-!
# A single division point on the original algebraic variety

For each denominator the two generator readings are the two lifts
of one algebraic point, with the coefficient field embedded in each
of the valuation rings. The power models will be constructed from
these points by scalar extension.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace IntegralSection.Chart.Framed
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A}
    {σ : L →+* ℂ} {C : H.Chart σ E} {ρ : ℂ ≃+* ℂ} [WeilData (Fibre E ρ)]
    {C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)}
    (Z : C.Framed B ρ C' 1 one_ne_zero)

structure DivisionField (N : ℕ) (hN : N ≠ 0) where
  k : Type
  [field : Field k]
  [number : NumberField k]
  f : Z.D.k →+* k
  α : Spec (of Z.X.O) ⟶ Spec (of k)
  α' : Spec (of Z.Y.O) ⟶ Spec (of k)
  left : α ≫ specMap f = Z.b.base
  right : α' ≫ specMap f = Z.b'.base
  fields : (algebraMap Z.Y.O ℂ).comp (Spec.preimage α').hom =
    (ρ : ℂ →+* ℂ).comp ((algebraMap Z.X.O ℂ).comp (Spec.preimage α).hom)
  t : Spec (of k) ⟶ Z.D.A.left
  base : t ≫ Z.D.A.hom = specMap f
  mark : Z.b.point (halfPoint N (divisionGenerator E hN)) = Z.X.arc.genericPt ≫ α ≫ t
  mark' : Z.b'.point (halfPoint N (divisionGenerator (Fibre E ρ) hN)) = Z.Y.arc.genericPt ≫ α' ≫ t

attribute [local instance] DivisionField.field DivisionField.number

namespace DivisionField
variable {Z} {N : ℕ} {hN : N ≠ 0} (F : Z.DivisionField N hN)

abbrev P := Z.b.factorThrough F.f F.α F.left
abbrev Q := Z.b'.factorThrough F.f F.α' F.right

abbrev X := F.P.cover N Z.V Z.rigid
abbrev Y := F.Q.cover N Z.V' Z.rigid'

abbrev upper := Z.D.expand F.f N
abbrev hJ := Z.D.expand_inversion F.f N

lemma reads : ∃ z : F.upper.Points, (F.X.fibre F.hJ).ReadsGenerator hN z ∧
    (F.Y.fibre F.hJ).ReadsGenerator hN z := by
  exact ⟨PowerBase.fieldPoint F.t F.base,F.P.marked _ F.base F.mark,F.Q.marked _ F.base F.mark'⟩

end DivisionField
end IntegralSection.Chart.Framed
end Colmez.Vacuum
