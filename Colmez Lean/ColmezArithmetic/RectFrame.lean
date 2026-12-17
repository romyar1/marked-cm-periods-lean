import ColmezArithmetic.RectCoherent
import ColmezArithmetic.RectSupport
import ColmezArithmetic.GraphRectangularLift
import ColmezArithmetic.StageBaseChart

/-!
# A fixed complex fibre of a period chart

We keep the complex scheme and the original uniformization when replacing
the arithmetic scheme by a base change. The cartesian projection is the
only scheme map in the frame that has to change.
-/

noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.Limits SharedLean.CM
open scoped Classical
namespace Colmez.Rect
open Vacuum.Refinement
attribute [local instance 2000] New.instModuleObjInt
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {n m : ℕ} {σ : K →+* ℂ} {η : L →+* ℂ}

structure Frame (C : HodgeChart K n) (σ : K →+* ℂ) where
  X : Over (Spec (of ℂ))
  [abelian : IsAbelianScheme X]
  p : (Over.map (complexBase σ)).obj X ⟶ C.A
  cart : IsGroupBaseChange (R := ℤ) (complexBase σ) p
  u : Uniformisation X (Fin n → ℂ)
  e : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ C.A)
  left : ∀ z, (u.expMap z).left ≫ p.left = (e z).left
  datum : IsPeriodDatumOn C.A C.z σ e u.lattice (Matrix.diagonal (C.t σ)) (C.κ σ)

attribute [instance] Frame.abelian
namespace Frame
variable {C : HodgeChart K n} {D : HodgeChart K m}

def ofExp [ModuleObj (𝓞 E) C.A] {τ : Fin n → E →ₐ[ℚ] K} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential C.A τ σ Λ)
    (h : IsPeriodDatumOn C.A C.z σ U.u Λ (Matrix.diagonal (C.t σ)) (C.κ σ)) :
    Frame C σ where
  X := fibre σ C.A
  p := projection σ C.A
  cart := by
    have hp := isGroupBaseChange_counit (O := 𝓞 E) (A := C.A) (complexBase σ)
    have h := IsGroupBaseChange.forgetAction _ _ hp
    exact h
  u := U.uniform
  e := U.u
  left := U.fibre_left
  datum := h

variable (P : Frame C σ) (Q : Frame D σ)

theorem read {f : C.A ⟶ D.A} [IsAdditive f] {g : P.X ⟶ Q.X}
    (hg : g.left ≫ Q.p.left = P.p.left ≫ f.left)
    {F : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)}
    (hF : ∀ z, Q.u.expMap (F z) = P.u.expMap z ≫ g) :
    Reads σ (C.t σ) (D.t σ)
      (tangentMapₗ f D.z C.chart D.chart (genDualBase_eq K)) F := by
  refine ⟨C.regular σ,D.regular σ,tangent_entry
    (IsTangentTransport.of_rectangular_hom f C.chart D.chart)
    P.datum Q.datum (D.regular σ) F ?_⟩
  intro z
  apply Over.OverMorphism.ext
  change (Q.e (F z)).left = (P.e z ≫ f).left
  rw [← Q.left,hF,Over.comp_left,Over.comp_left,Category.assoc,hg,
    ← Category.assoc,P.left]

variable [Algebra K L]
    (P₀ : Frame C (η.comp (algebraMap K L)))

theorem extend_projection :
    ∃ p : (Over.map (complexBase η)).obj P₀.X ⟶ (C.extend L).A,
      IsGroupBaseChange (R := ℤ) (complexBase η) p ∧
      p.left ≫ (C.projection L).left = P₀.p.left := by
  obtain ⟨p,hp,h⟩ := ModelDescent.factor_linear_base_change _ _
    (complexBase_comp_intBase η) P₀.cart
  have hc := IsGroupBaseChange.forgetAction _ _ hp
  exact ⟨p,hc,h⟩

def extend : Frame (C.extend L) η where
  X := P₀.X
  p := P₀.extend_projection.choose
  cart := P₀.extend_projection.choose_spec.1
  u := P₀.u
  e := (C.restrictPoints L η).symm.toAddMonoidHom.comp P₀.e
  datum := C.extend_period L η P₀.datum
  left := by
    intro z
    let R := C.restrictPoints L η
    have h : (R.symm (P₀.e z)).left ≫ (C.projection L).left = (P₀.e z).left :=
      congrArg CommaMorphism.left (R.apply_symm_apply (P₀.e z))
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg ((P₀.u.expMap z).left ≫ ·) P₀.extend_projection.choose_spec.2).trans
          ((P₀.left z).trans h.symm))
    · exact ((Category.assoc _ _ _).trans (congrArg ((P₀.u.expMap z).left ≫ ·)
        (Over.w P₀.extend_projection.choose))).trans (by
          change (P₀.u.expMap z).left ≫ P₀.X.hom ≫ complexBase η = _
          rw [← Category.assoc,Over.w]
          exact (Over.w (R.symm (P₀.e z))).symm)

theorem extend_left :
    P₀.extend.p.left ≫ (C.projection L).left = P₀.p.left :=
  P₀.extend_projection.choose_spec.2

end Frame
end Colmez.Rect
