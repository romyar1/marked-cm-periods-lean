import ColmezArithmetic.CMModel
import Lib.Shimura.AbelianScheme.Pairings
import Lib.CM.Colmez.BaseChangePeriodDatum
import Lib.CM.Colmez.PrimitiveChart

/-!
# Extension of a Hodge chart to a larger coefficient field

The complex point equivalence preserves the named period lattice. This keeps
the two lattices dual for the same Hodge pairing after extension.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.HodgeChart
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (C : HodgeChart K n)
    (T : Type) [Field T] [NumberField T] [Algebra K T]

abbrev projection : (Over.map (intBase K T)).obj ((Over.pullback (intBase K T)).obj C.A) ⟶ C.A := (Over.mapPullbackAdj (intBase K T)).counit C.A
/-- Forget the scalar action on points, retaining the underlying group map. -/
theorem integerCart {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [AddObj A] [AddObj A']
    {b : S' ⟶ S} {p : (Over.map b).obj A' ⟶ A}
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']
    (h : IsGroupBaseChange (R := O) b p) :
    @IsGroupBaseChange S S' b A _ ℤ _ New.instModuleObjInt A' _ New.instModuleObjInt p := by
  have hp := h.isPullback
  have ha (U : Over S') (x y : U ⟶ A') :
      (Over.map b).map (x + y) ≫ p = (Over.map b).map x ≫ p + (Over.map b).map y ≫ p :=
    h.pointEquiv.map_add x y
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj ℤ A' := New.instModuleObjInt
  refine ⟨hp,?_⟩
  intro U
  let q : (U ⟶ A') →+ ((Over.map b).obj U ⟶ A) :=
    AddMonoidHom.mk' (fun x => (Over.map b).map x ≫ p) (ha U)
  exact ⟨q.map_add,fun m x => map_zsmul q m x⟩


abbrev cartesian := integerCart <| isGroupBaseChange_counit (O := ℤ) (A := C.A) (intBase K T)

attribute [local instance 2000] New.instModuleObjInt
section
def extend : HodgeChart T n where
  A := (Over.pullback (intBase K T)).obj C.A
  sm := (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
    (C.cartesian T).isPullback C.sm
  V := (C.projection T).left ⁻¹ᵁ C.V
  z := pullChart (C.projection T) C.z
  m := fun a => (C.m a).map (ofHom (algebraMap K T))
  chart := by
    have h := isLieChart_pullChart (C.cartesian T) C.chart
    exact h
  t := fun σ => C.t (σ.comp (algebraMap K T))
  regular := fun σ => C.regular (σ.comp (algebraMap K T))
  κ := fun σ => C.κ (σ.comp (algebraMap K T))
  pos := fun σ => C.pos (σ.comp (algebraMap K T))

/-- The restriction to complex points over the smaller field. -/
abbrev restrictPoints (σ : T →+* ℂ) :
    (Over.mk (complexBase σ) ⟶ (C.extend T).A) ≃+
      (Over.mk (complexBase (σ.comp (algebraMap K T))) ⟶ C.A) :=
  (C.cartesian T).pushAddEquiv (complexBase_comp_intBase σ)

set_option maxHeartbeats 800000 in
theorem extend_period (σ : T →+* ℂ)
    {e : (Fin n → ℂ) →+ (Over.mk (complexBase (σ.comp (algebraMap K T))) ⟶ C.A)}
    {Λ : Submodule ℤ (Fin n → ℂ)}
    (h : IsPeriodDatumOn C.A C.z (σ.comp (algebraMap K T)) e Λ
      (Matrix.diagonal (C.t (σ.comp (algebraMap K T)))) (C.κ (σ.comp (algebraMap K T)))) :
    IsPeriodDatumOn (C.extend T).A (C.extend T).z σ
      ((C.restrictPoints T σ).symm.toAddMonoidHom.comp e) Λ
      (Matrix.diagonal ((C.extend T).t σ)) ((C.extend T).κ σ) := by
  obtain ⟨D,hk,hs,hh,hD,hκ,hd,ht,hu⟩ := h
  let R := C.restrictPoints T σ
  let u := R.symm.toAddMonoidHom.comp e
  have hu' (v : Fin n → ℂ) : (u v).left ≫ (C.projection T).left = (e v).left :=
    congrArg CommaMorphism.left (R.apply_symm_apply (e v))
  refine ⟨D,fun v => ?_, R.symm.surjective.comp hs,fun v => ?_,hD,hκ,
    fun v i => ?_,ht,?_⟩
  · rw [← hk v]
    exact R.symm.map_eq_zero_iff
  · apply holomorphicAt_of_comp_left (C.cartesian T).isPullback σ (fun w => u w)
    have eq : (fun w => (u w).left ≫ (C.projection T).left) = fun w => (e w).left := funext hu'
    exact eq.symm ▸ hh v
  · have eq : (fun w => PointFn.ofSection ((C.extend T).z i) (of ℂ) (u w).left) =
        fun w => PointFn.ofSection (C.z i) (of ℂ) (e w).left := by
      funext w
      rw [← hu' w]
      exact ofSection_pull (C.z i) (of ℂ) (u w).left
    change fderiv ℂ (fun w => PointFn.ofSection ((C.extend T).z i) (of ℂ) (u w).left)
      0 _ = _
    rw [eq]
    exact hd v i
  · intro W _ γ hγ
    obtain ⟨f,hf⟩ := hu (R.toAddMonoidHom.comp γ) (hγ.comp_hom (C.projection T).left)
    exact ⟨f,fun w => R.injective ((R.apply_symm_apply _).trans (hf w))⟩

theorem extend_paired {D : HodgeChart K n} (h : C.Paired D) :
    (C.extend T).Paired (D.extend T) := by
  intro σ
  obtain ⟨e,f,Λ,ht,hΛ,he,hf⟩ := h (σ.comp (algebraMap K T))
  exact ⟨_,_,Λ,ht,hΛ,C.extend_period T σ he,D.extend_period T σ hf⟩

end
end Colmez.HodgeChart
