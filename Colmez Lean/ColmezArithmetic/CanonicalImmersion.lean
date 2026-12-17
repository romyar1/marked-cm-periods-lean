import ColmezArithmetic.SingleScheme

/-!
# Lifting the complex CM action to a split field of definition

Start with the local immersion of the complex Lie group at just one
embedding. Extension of the integral model lifts this immersion and
preserves its action on each axis. Projectivity at one complex place
also suffices for the base-change identity for the Faltings height.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  [Field T] [NumberField T] {n : ℕ}

/-- Only the complex labels occur in the action, with no splitting
hypothesis on the field of definition of the scheme. -/
def ComplexLieType (A : Over (Spec (of (𝓞 L)))) [AddObj A] [ModuleObj (𝓞 E) A]
    (σ : L →+* ℂ) (e : Fin n → E →ₐ[ℚ] ℂ) : Prop :=
  ∃ u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A),
    IsHolomorphicImmersionAt (fun v => (u v).left) 0 ∧
    ∀ (a : 𝓞 E) v, u ((Matrix.diagonal fun i => e i a).mulVec v) = a • u v

section
variable {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    (φ : L →+* T) (σ' : T →+* ℂ) (e : Fin n → E →ₐ[ℚ] T)

omit [NumberField L] in
set_option maxHeartbeats 1700000 in
theorem ComplexLieType.extend
    (hu : ComplexLieType A (σ'.comp φ) (fun i => σ'.toRatAlgHom.comp (e i))) :
    letI := φ.toAlgebra
    ComplexType ((Over.pullback (intBase L T)).obj A) e := by
  obtain ⟨u,hi,ha⟩ := hu
  let : Algebra L T := φ.toAlgebra
  let p : (Over.map (intBase L T)).obj ((Over.pullback (intBase L T)).obj A) ⟶ A :=
    (Over.mapPullbackAdj (intBase L T)).counit A
  have h := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBase L T)
  have hb := complexBase_comp_intBase (K := L) σ'
  let R := h.pushAddEquiv hb
  let w := R.symm.toAddMonoidHom.comp u
  have hp (v : Fin n → ℂ) : (w v).left ≫ p.left = (u v).left :=
    congrArg CommaMorphism.left (R.apply_symm_apply (u v))
  refine ⟨σ',w,⟨?_,?_⟩,?_⟩
  · apply holomorphicAt_of_comp_left h.isPullback σ' (fun v => w v)
    have he : (fun v => (w v).left ≫ p.left) = fun v => (u v).left := funext hp
    exact he.symm ▸ hi.1
  · intro v hv
    apply hi.2
    apply isFirstOrderConst_iff.mpr
    intro V s hs
    have hin : LandsIn (w 0).left (p.left ⁻¹ᵁ V) := landsIn_preimage.mpr (by rw [hp]; exact hs)
    have he : (fun z => PointFn.ofSection s (of ℂ) (u z).left) =
        fun z => PointFn.ofSection (p.left.app V s) (of ℂ) (w z).left := by
      funext z
      rw [← hp]
      exact (ofSection_pull (p := p) s (of ℂ) (w z).left).symm
    rw [he]
    exact isFirstOrderConst_iff.mp hv _ _ hin
  · intro a v
    apply R.injective
    exact (R.apply_symm_apply _).trans ((ha a v).trans
      ((congrArg (a • ·) (R.apply_symm_apply (u v)).symm).trans (h.push_smul hb a (w v)).symm))
end

namespace CMExponential
variable {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] {σ : L →+* ℂ}

set_option maxHeartbeats 1400000 in
theorem Projective.hasHeight (h : Projective (fibre σ A)) (sm : SmoothOfRelativeDimension n A.hom) :
    HasHeight A := by
  apply hasHeight_of_uniformisation sm
  intro τ
  obtain ⟨J,_,N,hn,_⟩ := h
  obtain ⟨s,hs⟩ := New.exists_ringEquiv_extend rfl σ τ σ.injective τ.injective
  exact ⟨fibre τ A,inferInstance,projection τ A,
    (isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase τ)).toInt,uniform_at sm hn τ s hs⟩

end CMExponential
end Colmez
