import ColmezArithmetic.SeparationWeilDiagonalMetric
import ColmezArithmetic.SeparationWeilFibre
import New.Derivatives.Vacuum.TraceOneThetaLine

/-!
# Finite marking from an identification of Picard classes

An algebraic comparison on the complex fibre transfers the automorphy
factor of the signed line. The projected exponential then determines
the finite generator tests and the pairing on the integral model.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety New.ThetaTori New.WeilData NumberField
open CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.VacuumDescent.AppellHumbertLine
open scoped Classical ComplexConjugate
namespace Colmez.Vacuum
open IntegralSection IntegralSection.Chart Refinement WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E]

section
variable {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] {X : Scheme.{0}}
    {I J : Type} {L : LineBundle Q.left I} {M : LineBundle X J}
    {v : Uniformisation Q (TorusSpace E)} (lat : v.lattice = realLattice E Unit)
    (F : CoverFrame (atGeneric (O := ℂ) v.expMap) L)
    (aut : ∀ l ∈ idealLattice E Unit, ∀ z i,
      F.value (z + realImage l) i = ahMultiplier l z * F.value z i)
    {q : TorusSpace E → (Spec (of ℂ) ⟶ X)} (p : Q.left ⟶ X)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p = q z)
    (cls : (M.pull p).picClass = L.picClass)

include lat F aut proj cls in
set_option maxHeartbeats 1400000 in
theorem signed_of_class :
    ∃ G : AnalyticFrame q M, G.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E) := by
  let Λ := idealLattice E Unit
  have period (a : Λ) (z) : atGeneric (O := ℂ) v.expMap (z + realImage a.val) =
      atGeneric (O := ℂ) v.expMap z :=
    v.atGeneric_add_of_mem _ (lat ▸ mem_realLattice.mpr ⟨_,a.property,rfl⟩) z
  obtain ⟨G,hG⟩ := F.exists_of_isomorphic (LineBundle.picClass_eq_iff.mp cls.symm)
    v.holomorphicAt (fun a : Λ => realImage a.val) (fun a => ahMultiplier a.val)
    period (fun a z i _ => aut _ a.property z i)
  let Y := G.ofProjection p proj
  refine ⟨⟨Y.value,Y.nonzero,Y.analytic,Y.transition⟩,?_⟩
  intro l hl z i hi
  obtain ⟨w,hw,rfl⟩ := mem_realLattice.mp hl
  let b : TorusSpace E →L[ℂ] TorusSpace E := .pi fun x => conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : TorusSpace E) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  have hm : signedFactor E (realImage w) = (stdLattice.semichar (finiteImage w))⁻¹ :=
    canonicalMultiplier_realImage hb w
  rw [hm]
  exact hG ⟨w,hw⟩ z i (landsIn_preimage.mpr ((proj z).symm ▸ hi))
end

namespace Poincare
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
    {J : Type} {M : LineBundle B.A.left J} {k : J}
local notation "f" => axisMap B U e i hs

set_option maxHeartbeats 2400000 in
theorem finite_of_class
    (ha : ∀ w : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e w)) a) = Φ w a)
    (hp : PolarizedClass B σ E M.picClass)
    (hi : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (M.opens k))
    {J' : Type} {N : LineBundle (fibre σ B.A).left J'}
    {v : Uniformisation (fibre σ B.A) (TorusSpace E)}
    (lat : v.lattice = realLattice E Unit)
    (F : CoverFrame (atGeneric (O := ℂ) v.expMap) N)
    (aut : ∀ l ∈ idealLattice E Unit, ∀ z j,
      F.value (z + realImage l) j = ahMultiplier l z * F.value z j)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ (projection σ B.A).left = (f z).left)
    (cls : (M.pull (projection σ B.A).left).picClass = N.picClass) :
    FiniteMarking U e i hs M k := by
  obtain ⟨G,hG⟩ := signed_of_class lat F aut _ proj cls
  have hem (z : TorusSpace E) : pointMap (v.expMap z) = f z := by
    apply Over.OverMorphism.ext
    rw [pointMap_left]
    simpa only [atGeneric_eq] using proj z
  have per (z : TorusSpace E) : Axis.linear e i (B.regular σ) hs z ∈ Λ ↔
      z ∈ realLattice E Unit := by
    rw [← U.ker,← lat,v.eq_zero_iff]
    change f z = 0 ↔ _
    rw [← hem,map_eq_zero_iff _ pointMap.injective]
  let H := SectionLine.trivial U
  let X := bareChart U e i hs H per
  have par := Change.symmetric_of_fibre (complexMap σ) (complexMap_injective σ)
    (A := B.A) (c := M.picClass) hp.1
  refine finite_of_original U e i hs ha hp hi ?_
    (X.pairing_of_signed_along G (bare_covers U e i hs H per)
      (bare_equivariant U e i hs H per ha) par hG)
  intro m hm
  change m • X.e (realImage (divisionGenerator E hm)) = 0
  rw [← map_nsmul,X.kernel]
  obtain ⟨hd,he⟩ := address_multiple (E := E) hm 1
  simpa only [show ((1 : 𝓞 E) : E) = 1 from rfl,one_smul] using division_of_approx hd he

end Poincare
end Colmez.Vacuum
