import ColmezArithmetic.GoodLocalizedChart
import ColmezArithmetic.HodgeCharts
import Lib.CM.Colmez.LieLatticeLocalBasis

/-!
# A chart on the abelian scheme at the chosen local zero section

We use Axiom Math's construction of a local basis of the Lie lattice.
The chart can depend on the place of the model field. The coordinates
below are the change from the fixed generic chart of the Hodge datum.
-/

noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.HodgeChart
open Local.Good
attribute [local instance] periodPrime

variable {L : Type} [Field L] [NumberField L] {n : ℕ} (C : HodgeChart L n)
    (p : Nat.Primes) (φ : L →+* PadicAlgCl p.val)

structure OriginChart where
  g : 𝓞 L
  unit : g ∉ (placeOfEmb φ).asIdeal
  W : C.A.left.Opens
  w : Fin n → Γ(C.A.left, W)
  m : ℤ → Matrix (Fin n) (Fin n) (of L)
  chart : IsLieChart C.A (genericBase L) W w m
  zero : LandsIn (0 : Over.mk (algDualBase L (Localization.Away g)) ⟶ C.A).left W

def originValue (D : C.OriginChart p φ) (v : C.lattice) (i : Fin n) : ℂ_[p.val] :=
  (φ (chartChange D.w C.chart (genDualBase_eq L) v.val i) : PadicAlgCl p.val)

set_option maxHeartbeats 650000 in
theorem exists_integral_origin : ∃ D : C.OriginChart p φ,
    CoordinateLattice (C.originValue p φ D) := by
  obtain ⟨g,ρ,W,w,m,hc,hg,hρ,hz,hi,hs⟩ :=
    exists_local_basis_lieLattice C.sm C.chart (placeOfEmb φ).asIdeal
  refine ⟨⟨g,hg,W,w,m,hc,hz⟩,?_⟩
  let e := chartChangeEquiv w C.chart hc (genDualBase_eq L)
  exact coordinateLattice_of_local_basis p φ C.lattice e hg ρ hρ hi hs

/-- Use one chart supplied by the local basis theorem. -/
def integralOrigin : C.OriginChart p φ := (C.exists_integral_origin p φ).choose

theorem integralOrigin_lattice :
    CoordinateLattice (C.originValue p φ (C.integralOrigin p φ)) :=
  (C.exists_integral_origin p φ).choose_spec

end Colmez.HodgeChart
