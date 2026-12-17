/-
The isogeny and descent arguments adapt Axiom Math c578e9b1, Apache-2.0,
Lib/Shimura/AbelianScheme/CMGoodArithmeticNeighbourhood.lean,
New/Derivatives/Vacuum/PhysicalCMPeriodKernel.lean and
New/Derivatives/Vacuum/PhysicalCMNumberFieldModel.lean.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilTorus
import Lib.Shimura.AbelianScheme.ArithmeticIsogenyQuotient
import New.Derivatives.Vacuum.PhysicalCMPeriodKernel

/-!
# Number-field descent of the marked torus

Specialize a projective model with the correct CM type and compare its
periods to those of the original torus. Algebraizing both diagonal maps
and descending their isogeny pair realizes the original complex group,
with its given order action, as a number-field fibre.
-/
noncomputable section
open New New.Space New.Variety AlgebraicGeometry CategoryTheory NumberField CommRingCat
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [CMType E]

private theorem change_fibre_by_iso {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {A : Over T} [AddObj A] [ModuleObj O A] {v : (Over.map b).obj Y ⟶ A}
    (h : IsGroupBaseChange (R := O) b v) (e : X ≅ Y) [IsLinear (R := O) e.hom] :
    IsGroupBaseChange (R := O) b ((Over.map b).map e.hom ≫ v) := by
  have sq : IsPullback e.hom.left X.hom Y.hom (𝟙 S) :=
    .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  refine ⟨?_, fun {Z} ↦ ?_⟩
  · change IsPullback (e.hom.left ≫ v.left) X.hom A.hom b
    simpa only [Category.id_comp] using sq.paste_horiz h.isPullback
  · have comp (z : Z ⟶ X) :
        (Over.map b).map z ≫ (Over.map b).map e.hom ≫ v = h.pointEquiv (z ≫ e.hom) := by
      simp only [IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc]
    constructor
    · intro x y
      simp only [comp, add_comp, map_add]
    · intro c x
      simp only [comp, IsLinear.smul_comp, map_smul]

def NumberFieldFibre (E : Type) [Field E] [CMType E]
    (A : Over (Spec (of ℂ))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A] : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (of K)))
    (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 E) X)
    (p : (Over.map (specMap K.val.toRingHom)).obj A ⟶ X),
    IsGroupBaseChange (R := 𝓞 E) _ p ∧
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom

set_option maxHeartbeats 1400000 in
theorem numberFieldFibre_of_uniformisation
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {I : Type} [Finite I] {L : LineBundle A.left I}
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ))
    (emb : L.IsProjEmbedding A.hom) (par : L.picClass.ParallelogramLaw)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom)
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z) :
    NumberFieldFibre E A := by
  obtain ⟨K,_,B,_,_,N,hN,hpar,hB,_,v,hv,_⟩ :=
    ERH.CMReduction.exists_numberField_ideal_uniformisation A L emb par dim u act
  let J := InfinitePlace E × Unit
  let φ (i : J) := Φ i.1
  have deg : Module.finrank ℚ E = 2 * Fintype.card J := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank,IsTotallyComplex.nrRealPlaces_eq_zero,zero_add]
    simp [J,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨f,g,c,d,m,hm,prod,forward,backward,gf,fg,_⟩ :=
    ERH.CMReduction.exists_complexPoint_isogenies φ deg v u hv act
  have hj := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (specMap K.val.toRingHom)
  obtain ⟨q,r,_,_,_,_,_,_,qr,rq,_⟩ :=
    ERH.VacuumDescent.CubicalFibreModel.algebraic_isogenies_of_diagonal_lifts
      v u (hN.of_isPullback hj.isPullback) (ModelDescent.parallelogram_base_change hj hpar)
      emb par f g c d m hm prod forward backward gf fg
  obtain ⟨F,_,_,X,_,_,e,_⟩ := ModelDescent.exists_numberField_of_isogeny
    (RingOfIntegers.basis E) B hB A q r hm qr rq
  have h := change_fibre_by_iso
    (isGroupBaseChange_counit (O := 𝓞 E) (A := X) (specMap F.val.toRingHom)) e
  have : IsSchemeTheoreticallyDominant (specMap F.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ F.val.injective
  exact ⟨F,inferInstance,X,inferInstance,inferInstance,_,h,
    ModelDescent.relativeDimension_of_complex_fibre X h.isPullback dim⟩

theorem ProjectiveTorus.descend [WeilData E] (h : ProjectiveTorus E) :
    ∃ (A : Over (Spec (of ℂ))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
      (J : Type) (_ : Finite J) (M : LineBundle A.left J)
      (u : Uniformisation A (InfinitePlace E × Unit → ℂ)),
      M.IsProjEmbedding A.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom ∧
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        u.expMap (fun p => Φ p.1 (d : E) * z p) = d • u.expMap z) ∧
      u.lattice = realLattice E Unit ∧ NumberFieldFibre E A := by
  obtain ⟨A,_,_,J,_,M,u,emb,par,dim,act,lat⟩ := h
  exact ⟨A,inferInstance,inferInstance,J,inferInstance,M,u,emb,par,dim,act,lat,
    numberFieldFibre_of_uniformisation u emb par dim act⟩

end Colmez
