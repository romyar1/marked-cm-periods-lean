import ColmezArithmetic.GoodSchemeZero
import ColmezArithmetic.GoodPointShrink
import ColmezArithmetic.GoodPointLaw

/-!
# Affine formal coordinates over the valuation ring of a model place
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
  Local.Good Local.SeriesPoint
open scoped Classical
attribute [local instance] periodPrime

variable {L : Type} [Field L] [NumberField L] {n : ℕ} {C : HodgeChart L n}
    {p : Nat.Primes} {φ : L →+* PadicAlgCl p.val} (D : C.OriginChart p φ)

def OriginChart.affine : Chart (ofHom (integralAt p φ)) C.A (Fin n) :=
  (affine_neighbourhood D.chart.1 D.lands).choose

theorem OriginChart.restrict : ∃ i : D.affine.W ≤ D.W,
    D.affine.z = fun t => C.A.left.presheaf.map (homOfLE i).op (D.w t) :=
  (affine_neighbourhood D.chart.1 D.lands).choose_spec

/-- The actual addition and doubling on the scheme at the model place. -/
def groupLaw (C : HodgeChart L n) (p : Nat.Primes) (φ : L →+* PadicAlgCl p.val) :
    IntegralLaw (Fin n) p.val := (C.integralOrigin p φ).affine.integralLaw

end Colmez.HodgeChart
