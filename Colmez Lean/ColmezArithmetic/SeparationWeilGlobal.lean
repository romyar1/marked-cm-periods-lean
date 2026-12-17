/-
The inverse-linearity calculation follows Axiom Math c578e9b1,
Lib/Shimura/AbelianScheme/GlobalGoodLineBundle.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilGoodData
import ColmezArithmetic.SeparationWeilCartesian
import ColmezArithmetic.SeparationIntegralPolarization
import ColmezArithmetic.SeparationWeilTorus
import Lib.Shimura.AbelianScheme.GlobalGoodModel
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.Shimura.AbelianScheme.CMSpreadLieChart

/-!
# Integral realization of a given signed class

Enlarge the number field as needed for good reduction. Factoring the
specified complex comparison through this extension keeps both the
full order action and the Picard class on the original complex group.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety New.ModelDescent AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits NumberField CommRingCat
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [CMType E]
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj A ⟶ X}
    {I : Type} {M : LineBundle X.left I}

private theorem linear_inverse {S : Scheme.{0}} {O : Type} [Ring O] {B C : Over S}
    [AddObj B] [AddObj C] [ModuleObj O B] [ModuleObj O C]
    (e : B ≅ C) [IsLinear (R := O) e.hom] : IsLinear (R := O) e.inv := by
  have hadd : IsAdditive e.inv := inferInstance
  refine { toIsAddMonHom := hadd, smul_id_comp := fun c => ?_ }
  rw [← cancel_mono e.hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    IsLinear.smul_comp,Iso.inv_hom_id]

set_option maxHeartbeats 2800000 in
theorem integralFibre_of_completed
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom)
    (par : M.picClass.ParallelogramLaw)
    (good : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), HasCompleteGoodModelAt X v) :
    IntegralFibre E A (M.pull p.left).picClass := by
  have symm : (M.pull (-𝟙 X).left).IsIsomorphic M := by
    apply LineBundle.picClass_eq_iff.mp
    have h := par.isSymmetric (𝟙 X)
    rw [← Pic.pull_picClass]
    simpa only [Pic.atPoint,Over.id_left,Pic.pull_id] using h
  obtain ⟨L,_,_,_,_,B,_,_,e,he,J,N,r,hr,hn,hgen⟩ :=
    exists_global_cm_model_and_symmetric_lineBundle_of_completed_models X good M symm
  let σ : L →ₐ[K] ℂ := IsAlgClosed.lift
  let f := specMap (algebraMap K L)
  let g := specMap (algebraMap (𝓞 L) L)
  let b := specMap σ.toRingHom
  have bf : b ≫ f = specMap K.val.toRingHom := spMap_comp_eq σ.comp_algebraMap
  have bg : b ≫ g = complexBase σ.toRingHom :=
    (Spec.map_comp (ofHom (algebraMap (𝓞 L) L)) (ofHom σ.toRingHom)).symm
  obtain ⟨u,hu,hu₀⟩ := factor_linear_base_change b f bf hp
  let : IsLinear (R := 𝓞 E) e.symm.hom := linear_inverse (O := 𝓞 E) e
  have ht := transport_linear_base_change hu e.symm
  have hv := isGroupBaseChange_counit (O := 𝓞 E) (A := B) g
  obtain ⟨q,hq,hq₀⟩ := compose_linear_base_changes bg ht hv
  have cls : (N.pull q.left).picClass = (M.pull p.left).picClass := by
    rw [hq₀,LineBundle.pull_comp,← Pic.pull_picClass,hgen,Pic.pull_picClass,
      ← LineBundle.pull_comp]
    change (M.pull ((u.left ≫ e.inv.left) ≫ e.hom.left ≫ pullback.fst X.hom f)).picClass = _
    rw [Category.assoc,← Category.assoc e.inv.left,← Over.comp_left,Iso.inv_hom_id,
      Over.id_left,Category.id_comp,hu₀]
  have hpar : N.picClass.ParallelogramLaw := by
    apply Vacuum.Change.symmetric_of_marked (Vacuum.IntegralSection.complexMap_injective σ.toRingHom) hq
    rw [Pic.pull_picClass,cls,← Pic.pull_picClass]
    exact Vacuum.Change.symmetric hp par
  have : IsSchemeTheoreticallyDominant (complexBase σ.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ (Vacuum.IntegralSection.complexMap_injective σ.toRingHom)
  exact ⟨L,inferInstance,inferInstance,σ.toRingHom,B,inferInstance,inferInstance,q,J,N,r,hq,
    relativeDimension_of_complex_fibre B hq.isPullback dim,hr,hn,hpar,cls⟩

end Colmez
