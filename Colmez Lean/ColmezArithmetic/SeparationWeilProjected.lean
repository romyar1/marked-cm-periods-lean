import ColmezArithmetic.SeparationWeilClassMarking
import ColmezArithmetic.SeparationWeilCartesian

/-!
# Transport along the marked complex projection

A Cartesian comparison with the chosen projective group gives the
period lattice of the arithmetic exponential and detects the Rosati
identity. The comparison of the line bundles is only in the Picard group.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.VacuumDescent.AppellHumbertLine
open scoped Classical
namespace Colmez.Vacuum.Poincare
open IntegralSection IntegralSection.Chart Refinement WeilComparison
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (New.Arakelov.complexBase σ)).obj Q ⟶ B.A}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    {J : Type} {M : LineBundle B.A.left J} {k : J}
    {J' : Type} {N : LineBundle Q.left J'}
    (cls : (M.pull p.left).picClass = N.picClass)
    (par : N.picClass.ParallelogramLaw)
    (adj : ∀ (a : 𝓞 E) ⦃T : Over (Spec (of ℂ))⦄ (x y : T ⟶ Q),
      N.picClass.pairing (a • x) y = N.picClass.pairing x (star a • y))

include hp cls par adj in
omit [WeilData E] in
set_option maxHeartbeats 1400000 in
theorem polarized_of_projection : PolarizedClass B σ E M.picClass := by
  let c := isGroupBaseChange_counit (O := 𝓞 E) (A := B.A) (New.Arakelov.complexBase σ)
  have hpar : M.picClass.ParallelogramLaw := by
    apply Change.symmetric_of_marked (complexMap_injective σ) hp
    rw [Pic.pull_picClass,cls]
    exact par
  refine ⟨Change.symmetric c hpar,fun a T x y => ?_⟩
  refine Change.adjoint c a (star a) (c := M.picClass) ?_ x y
  intro Y v w
  refine Change.adjoint_of_marked (complexMap_injective σ) hp a (star a) ?_ v w
  intro Z z t
  rw [Pic.pull_picClass,cls]
  exact adj a z t

variable (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)
local notation "f" => axisMap B U e i hs

include hp cls par adj in
set_option maxHeartbeats 2300000 in
theorem finite_of_projection
    (ha : ∀ w : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e w)) a) = Φ w a)
    (hi : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (M.opens k))
    {v : Uniformisation Q (TorusSpace E)}
    (lat : v.lattice = realLattice E Unit)
    (F : CoverFrame (atGeneric (O := ℂ) v.expMap) N)
    (aut : ∀ l ∈ idealLattice E Unit, ∀ z j,
      F.value (z + realImage l) j = ahMultiplier l z * F.value z j)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p.left = (f z).left) :
    FiniteMarking U e i hs M k := by
  have pol := polarized_of_projection hp cls par adj
  obtain ⟨G,hG⟩ := signed_of_class lat F aut _ proj cls
  have hem (z : TorusSpace E) : (liftBase σ).hom ≫ hp.pointEquiv (v.expMap z) = f z := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (v.expMap z).left ≫ p.left = _
    rw [Category.id_comp]
    simpa only [atGeneric_eq] using proj z
  have per (z : TorusSpace E) : Axis.linear e i (B.regular σ) hs z ∈ Λ ↔
      z ∈ realLattice E Unit := by
    rw [← U.ker,← lat,v.eq_zero_iff]
    change f z = 0 ↔ _
    rw [← hem,← cancel_epi (liftBase σ).inv,← Category.assoc,
      Iso.inv_hom_id,Category.id_comp,comp_zero,map_eq_zero_iff _ hp.pointEquiv.injective]
  let H := SectionLine.trivial U
  let X := bareChart U e i hs H per
  have hpar := Change.symmetric_of_fibre (complexMap σ) (complexMap_injective σ)
    (A := B.A) (c := M.picClass) pol.1
  refine finite_of_original U e i hs ha pol hi ?_
    (X.pairing_of_signed_along G (bare_covers U e i hs H per)
      (bare_equivariant U e i hs H per ha) hpar hG)
  intro m hm
  change m • X.e (realImage (divisionGenerator E hm)) = 0
  rw [← map_nsmul,X.kernel]
  obtain ⟨hd,he⟩ := address_multiple (E := E) hm 1
  simpa only [show ((1 : 𝓞 E) : E) = 1 from rfl,one_smul] using division_of_approx hd he

end Colmez.Vacuum.Poincare
