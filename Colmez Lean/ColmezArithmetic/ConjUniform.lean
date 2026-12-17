import ColmezArithmetic.ConjConstruction
import ColmezArithmetic.SeparationWeilSelfDual
import ColmezArithmetic.GraphFibre

/-!
# Signed axes in the original stage ordering
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Colmez.CMExponential Colmez.Vacuum.Refinement
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {E K : Type} [Field E] [CMType E] [Field K] [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {ι η : K →+* ℂ} {ρ : ℂ ≃+* ℂ} {n : ℕ}
    {e : Fin n → E →ₐ[ℚ] K} {Λ Δ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential M.group e ι Λ)
    (V : CMExponential M.group e η Δ)

/-- Both constructions project to the same section of the integral model. -/
theorem marked_uniform (x : Fin n → ℂ) :
    markedExpMap (M := M) U.uniform x = U.u x := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (U.uniform.expMap x).left ≫ (projection ι M.group).left = _
  rw [Category.id_comp]
  exact U.fibre_left _

variable (b : InfinitePlace E ≃ Fin n)

def permute : (InfinitePlace E → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ b.symm).toContinuousLinearEquiv

theorem permute_apply (x : InfinitePlace E → ℂ) (i : Fin n) :
    permute b x i = x (b.symm i) := rfl

theorem permuted_action
    (hb : ∀ v, ∀ a : 𝓞 E, η (e (b v) a) = ρ (Φ v (a : E)))
    (a : 𝓞 E) (x : InfinitePlace E → ℂ) :
    markedExpMap (M := M) (V.uniform.ofLinearEquiv (permute b))
      (fun i => ρ (Φ i (a : E)) * x i) =
      a • markedExpMap (M := M) (V.uniform.ofLinearEquiv (permute b)) x := by
  change markedExpMap (M := M) V.uniform (permute b _) =
    a • markedExpMap (M := M) V.uniform (permute b x)
  rw [marked_uniform, marked_uniform,← V.action]
  apply congrArg V.u
  funext k
  obtain ⟨v,rfl⟩ := b.surjective k
  rw [Matrix.mulVec_diagonal,permute_apply,permute_apply,hb,Equiv.symm_apply_apply]

variable [WeilData E]

theorem native_marked
    (hb : ∀ v, ∀ a : 𝓞 E, ι (e (b v) a) = Φ v (a : E))
    (native : SignedAxes M ι E (markedExpMap (M := M) (U.uniform.ofLinearEquiv (placeCoordinates b)))) :
    ∃ C : GeometricFibreChart ι M E, C.IsCMMarked := by
  obtain ⟨C,hC,_⟩ := native.marked (by
    intro a z
    change markedExpMap (M := M) U.uniform (placeCoordinates b _) =
      a • markedExpMap (M := M) U.uniform (placeCoordinates b z)
    rw [marked_uniform,marked_uniform,← U.action]
    apply congrArg U.u
    funext k
    obtain ⟨v,rfl⟩ := b.surjective k
    rw [Matrix.mulVec_diagonal,placeCoordinates_apply,placeCoordinates_apply,hb,Equiv.symm_apply_apply]
    rfl)
  exact ⟨C,hC⟩

/-- The output is diagonal in the supplied stage labels, without choosing a
second ordering for the conjugate CM type. -/
theorem signed_diagonal
    (hb : ∀ v, ∀ a : 𝓞 E, ι (e (b v) a) = Φ v (a : E))
    (cert : UnitCertificate E) (par : M.line.picClass.ParallelogramLaw)
    (graph : (ratio M.line (characteristic E)).picClass = 0)
    (hη : ρ.toRingHom.comp ι = η)
    (native : SignedAxes M ι E (markedExpMap (M := M) (U.uniform.ofLinearEquiv (placeCoordinates b))))
    {J : Type} [Finite J] {N : LineBundle (fibre ι M.group).left J} {d : ℕ}
    (emb : N.IsProjEmbedding (fibre ι M.group).hom)
    (cls : N.picClass = d • (M.line.pull (projection ι M.group).left).picClass) :
    ∃ (W : WeilData (Fibre E ρ)) (q : Fin n → ℂ)
      (p : TorusSpace (Fibre E ρ) ≃L[ℂ] (Fin n → ℂ)),
      (∀ i, q i ≠ 0) ∧ (∀ z i, p z i = q i * z (places E ρ (b.symm i),())) ∧
      (letI := W
       SignedAxes M η (Fibre E ρ) (markedExpMap (M := M) (V.uniform.ofLinearEquiv p))) := by
  obtain ⟨C,hC⟩ := native_marked (M := M) U b hb native
  have labels (v) (a : 𝓞 E) : η (e (b v) a) = ρ (Φ v (a : E)) := by
    rw [← hη,RingHom.comp_apply,hb]
    rfl
  obtain ⟨W,q,p,hq,hp,H⟩ := exists_signed_axes (M := M) cert par graph hη C hC emb cls
    (V.uniform.ofLinearEquiv (permute b)) (permuted_action (M := M) V b labels)
  refine ⟨W, q ∘ b.symm, p.trans (permute b), fun i => hq _, ?_, H⟩
  exact fun z i => hp z (b.symm i)

end Colmez.Vacuum.IdealPeriods
