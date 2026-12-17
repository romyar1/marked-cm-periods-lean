import ColmezArithmetic.SeparationWeilSignedMark
import ColmezArithmetic.TateCharts

/-!
# The original cubical chart of the geometric signed line

The line on the integral model may be represented by any atlas.
The projection identifies the specified point map and its kernel.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum Vacuum.IntegralSection Vacuum.Poincare Vacuum.Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (complexBase σ)).obj Q ⟶ B.A}
    {J : Type} {M : LineBundle B.A.left J}
    {J' : Type} {N : LineBundle Q.left J'}
    {v : Uniformisation Q (TorusSpace E)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

local notation "f" => axisMap B U e i hs

set_option maxHeartbeats 2000000 in
theorem SignedLine.signed_axes (S : SignedLine v N)
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (lat : v.lattice = realLattice E Unit)
    (cls : (M.pull p.left).picClass = N.picClass)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p.left = (f z).left)
    {r : J → PointFn (Spec (of (𝓞 L)))}
    (hr : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left).IsFrame r)
    (par : M.picClass.ParallelogramLaw) :
    SignedAxes (ERH.VacuumDescent.CubicalFibreModel.ofParallelogram B.A M r hr par) σ E
      (axisMap B U e i hs) := by
  obtain ⟨F,_,_,aut,_⟩ := S.reading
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
  exact X.geometric_chart G hG par hr (bare_covers U e i hs H per)

end Colmez
