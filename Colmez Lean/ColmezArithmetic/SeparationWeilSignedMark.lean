import ColmezArithmetic.SeparationWeilSignedClass
import ColmezArithmetic.SeparationWeilProjected

/-!
# The signed geometric class supplies every finite pairing test

The projection is the chosen Cartesian comparison with the arithmetic
group. Its equality with the exponential along the specified axes is
the only analytic comparison used in the construction.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum Vacuum.IntegralSection Vacuum.Poincare
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (complexBase σ)).obj Q ⟶ B.A}
    {J : Type} {M : LineBundle B.A.left J} {k : J}
    {J' : Type} {N : LineBundle Q.left J'}
    {v : Uniformisation Q (TorusSpace E)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

set_option maxHeartbeats 1700000 in
theorem SignedLine.marking (S : SignedLine v N)
    (ha : ∀ w : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e w)) a) = Φ w a)
    (hi : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (M.opens k))
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (lat : v.lattice = realLattice E Unit)
    (cls : (M.pull p.left).picClass = N.picClass)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p.left = (axisMap B U e i hs z).left) :
    FiniteMarking U e i hs M k := by
  obtain ⟨F,_,_,aut,_⟩ := S.reading
  exact finite_of_projection hp cls S.parallelogram S.adjoint U e i hs ha hi lat F aut proj

end Colmez
