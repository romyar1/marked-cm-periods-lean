import ColmezArithmetic.SeparationWeilTorus
import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-!
# The geometric data of the signed line

The quotient of consecutive theta powers and the normalized vacuum
reading are both attached to the chosen marked uniformization.
-/
noncomputable section
open New New.Space New.Variety New.ThetaTori NumberField AlgebraicGeometry CategoryTheory CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.VacuumDescent.AppellHumbertLine
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ))

structure SignedLine {I : Type} (L : LineBundle A.left I) : Prop where
  quotient : IsThetaQuotient u L (fockForm (InfinitePlace E × Unit))
    (canonicalMultiplier (fockForm _) (cmActionFock E Unit (traceOneStarInt E)))
  ample : HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) u.expMap) 2
  cube : L.picClass.CubeLaw
  parallelogram : L.picClass.ParallelogramLaw
  adjoint : ∀ (a : 𝓞 E) ⦃T : Over (Spec (of ℂ))⦄ (x y : T ⟶ A),
    L.picClass.pairing (a • x) y = L.picClass.pairing x (star a • y)
  symmetric : (L.pull (-𝟙 A).left).IsIsomorphic L
  kernel : ∀ x : ComplexPoint A, (L.pull (translation x).left).picClass = L.picClass ↔ x = 0
  reading : ∃ (F : CoverFrame (atGeneric (O := ℂ) u.expMap) L) (t : L.H0 ℂ),
    t ≠ 0 ∧ (∀ l ∈ idealLattice E Unit, ∀ z i,
      F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
      LandsIn (u.expMap z).left (L.opens i) →
        F.value z i * t.val i (of ℂ) (u.expMap z).left = entireTheta (stdSpace E Unit).vacElem z

end Colmez
