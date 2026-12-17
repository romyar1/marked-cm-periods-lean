import ColmezArithmetic.ConjHodge
import ColmezArithmetic.ConjComparison
import ColmezArithmetic.SeparationWeilSelfDual
import ColmezArithmetic.SeparationTripleDescent

/-!
# Conjugation of the projective Riemann form in signed coordinates
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open ERH.Colmez Colmez.CMExponential New.Arakelov
open Colmez.Vacuum.Refinement
attribute [local instance 2000] New.instModuleObjInt

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000

variable {E E' K : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    [Field K] [NumberField K] {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {ι η : K →+* ℂ} {ρ : ℂ ≃+* ℂ} {n d : ℕ}
    {J : Type} {N : LineBundle (fibre ι M.group).left J}
    {u : Uniformisation (fibre ι M.group) (Fin n → ℂ)}
    {v w : Uniformisation (fibre η M.group) (Fin n → ℂ)}

omit [WeilData E] in
private theorem permuted (b : InfinitePlace E ≃ Fin n) (x y : TorusSpace E) :
    (fockForm (Fin n)).riemannForm (placeCoordinates b x) (placeCoordinates b y) =
      (fockForm (InfinitePlace E × Unit)).riemannForm x y := by
  have h := placeCoordinates_pairing b x y
  rw [hodgePeriodPairing_eq_neg_riemannForm,hodgePeriodPairing_eq_neg_riemannForm] at h
  exact neg_injective h

omit [NumberField K] in
/-- Conjugation of the projective polarization in two arbitrary signed frames.
The result retains the algebraic endomorphism relation on the second exponential. -/
theorem polarized_conjugate
    (b : InfinitePlace E ≃ Fin n)
    (p : TorusSpace E' ≃L[ℂ] (Fin n → ℂ))
    (native : SignedAxes M ι E (markedExpMap (M := M) (u.ofLinearEquiv (placeCoordinates b))))
    (target : SignedAxes M η E' (markedExpMap (M := M) (v.ofLinearEquiv p)))
    (emb : N.IsProjEmbedding (fibre ι M.group).hom)
    (cls : N.picClass = d • (M.line.pull (projection ι M.group).left).picClass)
    (conj : IsConjDualPair (σ₀ := ι.comp (algebraMap (𝓞 K) K))
      (σ := η.comp (algebraMap (𝓞 K) K)) ρ N
      (projection ι M.group) (projection ι M.group)
      (projection η M.group) (projection η M.group) u u v w) :
    ∃ R : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ),
      (∀ z, w.expMap (R z) = -(d • v.expMap z)) ∧
      ∀ x y, hodgePeriodPairing _ (R (p x)) (p y) = d • (fockForm (InfinitePlace E' × Unit)).riemannForm x y := by
  obtain ⟨f,g,hf,_,ef,eg,⟨D⟩⟩ := conj
  have hp := IsPullback.of_hasPullback M.group.hom
    (ERH.VacuumDescent.CubicalFibreModel.complexBase ι)
  have he : f = g := by
    apply Over.OverMorphism.ext
    exact hp.hom_ext (ef.trans eg.symm) ((Over.w f).trans (Over.w g).symm)
  subst g
  have hform (x y) : D.form.riemannForm x y = d • (fockForm (Fin n)).riemannForm x y := by
    obtain ⟨x,rfl⟩ := (placeCoordinates b).surjective x
    obtain ⟨y,rfl⟩ := (placeCoordinates b).surjective y
    rw [permuted]
    exact comparison u (placeCoordinates b) native emb.isLinearSystem cls D.frame D.data D.shift x y
  have eD := emb.of_isPullback hf.isPullback
  have clsD : (N.pull f.left).picClass =
      d • (M.line.pull (projection η M.group).left).picClass := by
    change Pic.pull f.left N.picClass = _
    erw [cls,map_nsmul (Pic.pull f.left)]
    apply congrArg (d • ·)
    change ((M.line.pull _).pull f.left).picClass = (M.line.pull _).picClass
    erw [← LineBundle.pull_comp,ef]
  refine ⟨D.repD.toContinuousLinearMap,conjugate_multiple D hf hform,?_⟩
  intro x y
  exact (D.repD_pairing _ _).trans
    (comparison v p target eD.isLinearSystem clsD D.frameD D.dataD D.shiftD x y)

end Colmez.Vacuum.IdealPeriods
