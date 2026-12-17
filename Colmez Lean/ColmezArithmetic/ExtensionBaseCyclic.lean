import ColmezArithmetic.ExtensionBaseDualLine

/-!
# A saturated Hodge inclusion from a cyclic Lie module

A global generator gives a surjection from the tensor algebra onto the
integral Lie lattice. Projectivity splits that surjection over the base.
Its dual therefore embeds as a saturated submodule of the codifferent.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM TensorProduct
open scoped Classical TensorProduct
namespace Colmez
variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L)) (hs : StableLie e M)

def GlobalCyclic : Prop :=
  ∃ m ∈ M, M ≤ Submodule.span (𝓞 L)
    (Set.range fun a : 𝓞 E => fun i => e i a * m i)

set_option maxHeartbeats 900000 in
theorem quotient_of_globalCyclic (h : GlobalCyclic e M) :
    ∃ q : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] M, Function.Surjective q ∧
      ∀ a : 𝓞 E, q ∘ₗ deRhamAction E (𝓞 L) a =
        latticeAction (fun i => integralLabel (e i)) M hs a ∘ₗ q := by
  obtain ⟨m,hm,hgen⟩ := h
  let t := latticeAction (fun i => integralLabel (e i)) M hs
  let b : 𝓞 E →+ M := AddMonoidHom.mk' (fun a => t a ⟨m,hm⟩) (by
    intro a c
    refine Subtype.ext (funext fun i => ?_)
    change e i ((a : E) + c) * m i = e i a * m i + e i c * m i
    rw [map_add,add_mul])
  have ht := TensorProduct.isBaseChange ℤ (𝓞 E) (𝓞 L)
  let q := ht.lift b.toIntLinearMap
  have hq (a) : q ((1 : 𝓞 L) ⊗ₜ[ℤ] a) = t a ⟨m,hm⟩ := ht.lift_eq _ _
  refine ⟨q,?_,?_⟩
  · have hl : M ≤ LinearMap.range (M.subtype.comp q) := by
      refine hgen.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨a,rfl⟩
      exact ⟨_,congrArg Subtype.val (hq a)⟩
    intro y
    obtain ⟨x,hx⟩ := hl y.property
    exact ⟨x,Subtype.ext hx⟩
  · intro a
    apply ht.algHom_ext
    intro c
    change q (((1 : 𝓞 L) ⊗ₜ[ℤ] a) * ((1 : 𝓞 L) ⊗ₜ[ℤ] c)) =
      t a (q ((1 : 𝓞 L) ⊗ₜ[ℤ] c))
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,hq,hq]
    refine Subtype.ext (funext fun i => ?_)
    change e i ((a : E) * c) * m i = e i a * (e i c * m i)
    rw [map_mul,mul_assoc]

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
theorem line_of_globalCyclic (hfg : M.FG) (h : GlobalCyclic e M) : DeRhamLine e M hs := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.FinitePresentation (𝓞 L) M := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) M := Module.Flat.projective_of_finitePresentation
  obtain ⟨q,hq,ha⟩ := quotient_of_globalCyclic e M hs h
  obtain ⟨r,hr⟩ := Module.projective_lifting_property q LinearMap.id hq
  obtain ⟨F,hF⟩ := Codifferent.dualLine E (𝓞 L)
  let H := Codifferent.line E (𝓞 L)
  let j := F.toLinearMap.comp q.dualMap
  let g := r.dualMap.comp F.symm.toLinearMap
  have hg : Function.LeftInverse g j := by
    intro ξ
    change r.dualMap (F.symm (F (q.dualMap ξ))) = ξ
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.ext fun x => congrArg ξ (LinearMap.congr_fun hr x)
  have : Module.IsTorsionFree (𝓞 L) H := Module.IsTorsionFree.trans (DeRhamFiber E (𝓞 L))
  refine ⟨H,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,j,hg.injective,
    HodgeChart.saturated_of_retraction j g hg,fun a ξ => ?_⟩
  change F ((ξ ∘ₗ _) ∘ₗ q) = _ • F (ξ ∘ₗ q)
  rw [← hF,LinearMap.comp_assoc,← ha]
  rfl

end Colmez
