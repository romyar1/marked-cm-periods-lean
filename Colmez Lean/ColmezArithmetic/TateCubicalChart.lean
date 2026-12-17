import ColmezArithmetic.SeparationWeilCubical
import ColmezArithmetic.SeparationWeilFibre
import New.Derivatives.Vacuum.MarkedCMConjugation

/-!
# Identifying the cubical chart used for the Tate comparison

The comparison is an equality of the specified maps to the original
integral scheme. In particular it preserves the chosen division points.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A}
    {σ : L →+* ℂ} {J : Type} {M : LineBundle B.A.left J} (C : H.Chart σ E)
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (par : M.picClass.ParallelogramLaw)
    {r : J → PointFn (Spec (of (𝓞 L)))}
    (hr : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left).IsFrame r)

include F aut in
set_option maxHeartbeats 1900000 in
theorem geometric_chart (hc : C.Covers) :
    ∃ D : GeometricFibreChart σ (ofParallelogram B.A M r hr par) E,
      markedExpMap (σ := σ) (M := ofParallelogram B.A M r hr par) D.uniformization = C.e := by
  obtain ⟨U,hU,hp⟩ := C.fibre_uniform hc
  obtain ⟨D,hD⟩ := C.cubical F hc.1 aut par hr
  let Y := ofParallelogram B.A M r hr par
  have he : markedExpMap (M := Y) (σ := σ) U = C.e := by
    apply AddMonoidHom.ext
    intro z
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (U.expMap z).left ≫ (projection σ B.A).left = _
    rw [Category.id_comp]
    have h := hp z
    rw [atGeneric_eq] at h
    exact h
  exact ⟨⟨U,hU,D,hD.trans he.symm⟩,he⟩

end Colmez.Vacuum.IntegralSection.Chart
