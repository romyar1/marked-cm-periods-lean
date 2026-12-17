import ColmezArithmetic.MeasuredOrder
import ColmezArithmetic.ExtensionBaseCyclic

/-!
# Local Hodge inclusions from local quotients of the CM algebra

A quotient up to a scalar outside the selected prime suffices. Dualize
the local quotient, identify the resulting dual with the extended
codifferent, then trivialize that invertible line at the chosen prime.
-/
noncomputable section
open NumberField Module New.Colmez TensorProduct SharedLean.CM
open scoped Classical TensorProduct
namespace Colmez.Measured

variable {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]

theorem section_up_to [Module.Projective R Y] (q : X →ₗ[R] Y) (s : R)
    (hs : ∀ v, ∃ x, q x = s • v) : ∃ w : Y →ₗ[R] X, ∀ v, q (w v) = s • v := by
  let g := (s • (LinearMap.id : Y →ₗ[R] Y)).codRestrict (LinearMap.range q)
    (fun v => hs v)
  have hq : Function.Surjective q.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨w,hw⟩ := Module.projective_lifting_property q.rangeRestrict g hq
  exact ⟨w,fun v => congrArg Subtype.val (LinearMap.congr_fun hw v)⟩

variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L)) (hs : StableLie e M)

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1600000 in
theorem hodge_of_quotients (hfg : M.FG)
    (h : ∀ P : Ideal (𝓞 L), P.IsMaximal →
      ∃ (q : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] M) (s : 𝓞 L), s ∉ P ∧
        (∀ v, ∃ x, q x = s • v) ∧ ∀ a : 𝓞 E, q ∘ₗ deRhamAction E (𝓞 L) a =
          latticeAction (fun j => integralLabel (e j)) M hs a ∘ₗ q) :
    IntegralHodge e M hs := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.FinitePresentation (𝓞 L) M := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) M := Module.Flat.projective_of_finitePresentation
  obtain ⟨F,hF⟩ := Codifferent.dualLine E (𝓞 L)
  intro P hp
  obtain ⟨q,s,hsP,hq,ha⟩ := h P hp
  obtain ⟨w,hw⟩ := section_up_to q s hq
  let D := DeRhamFiber E (𝓞 L)
  let H := Codifferent.line E (𝓞 L)
  obtain ⟨u,y,d,hd,hu⟩ := invertible_at_base (S := D) (M := H) P
  let v : D →ₗ[𝓞 L] H := ((LinearMap.id (R := D) (M := D)).smulRight y).restrictScalars (𝓞 L)
  let f := u.restrictScalars (𝓞 L) ∘ₗ F.toLinearMap ∘ₗ q.dualMap
  let g := w.dualMap ∘ₗ F.symm.toLinearMap ∘ₗ v
  refine ⟨f,g,d * s,hp.isPrime.mul_notMem hd hsP,?_,?_⟩
  · intro ξ
    change w.dualMap (F.symm (u (F (q.dualMap ξ)) • y)) = _
    rw [hu,algebraMap_smul,map_smul,LinearEquiv.symm_apply_apply,map_smul,mul_smul]
    apply congrArg (fun t => d • t)
    exact LinearMap.ext fun z => (congrArg ξ (hw z)).trans (map_smul ξ s z)
  · intro a ξ
    change u (F ((ξ ∘ₗ _) ∘ₗ q)) = ((1 : 𝓞 L) ⊗ₜ[ℤ] a) * u (F (ξ ∘ₗ q))
    rw [LinearMap.comp_assoc,← ha,← LinearMap.comp_assoc,hF,map_smul,smul_eq_mul]

end Colmez.Measured
