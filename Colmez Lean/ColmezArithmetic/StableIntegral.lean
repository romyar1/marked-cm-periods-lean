/-
The inverse-linearity calculation follows Axiom Math c578e9b1,
Lib/Shimura/AbelianScheme/GlobalGoodLineBundle.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.StableInertia
import ColmezArithmetic.CanonicalTangentHeight
import Lib.Shimura.AbelianScheme.CMGaloisArithmeticModel
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.Shimura.AbelianScheme.CMSpreadLieChart
import New.Derivatives.Vacuum.ComplexFibreHeight

/-!
# Potential good reduction and the stable height

The integral model is obtained over a finite Galois extension of the
field of definition. Its generic fibre is the base change of the
given variety, with its full order action. The original complex fibre
computes the same height.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety New.ModelDescent AlgebraicGeometry
open CategoryTheory NumberField CommRingCat SharedLean.CM
open scoped Classical
namespace Colmez.Stable
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} {S : EmbeddingType E} {e : Fin n → E →ₐ[ℚ] ℂ}

theorem degree_of_range (hi : Function.Injective e) (hr : Set.range e = S.val) :
    2 * n = Module.finrank ℚ E := by
  let η := (galoisClosureC E).val
  let ρ := splitMark (IsAlgClosed.lift : E →ₐ[ℚ] ℂ)
  have inj : Function.Injective (fun i => η.comp (typeLabel η S i)) :=
    fun _ _ he => typeLabel_injective η S (AlgHom.ext fun x => η.injective (AlgHom.congr_fun he x))
  have h := congrArg Set.ncard (hr.trans (typeLabel_complex_range ρ η S).symm)
  rw [Set.ncard_range_of_injective hi,
    Set.ncard_range_of_injective inj,
    Nat.card_fin,Nat.card_fin] at h
  exact (congrArg (2 * ·) h).trans (typeDimension_eq η S ρ)

private theorem linear_inverse {D : Scheme.{0}} {O : Type} [Ring O] {B C : Over D}
    [AddObj B] [AddObj C] [ModuleObj O B] [ModuleObj O C]
    (j : B ≅ C) [IsLinear (R := O) j.hom] : IsLinear (R := O) j.inv := by
  have hadd : IsAdditive j.inv := inferInstance
  refine { toIsAddMonHom := hadd, smul_id_comp := fun c => ?_ }
  rw [← cancel_mono j.hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    IsLinear.smul_comp,Iso.inv_hom_id]

variable {C : Over (Spec (of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (hi : Function.Injective e) (hr : Set.range e = S.val)
    (dim : SmoothOfRelativeDimension n C.hom)
    (u : Uniformisation C (Fin n → ℂ))
    (act : ∀ (a : 𝓞 E) z, u.expMap (fun i => e i (a : E) * z i) = a • u.expMap z)

include hp hi hr dim act in
set_option maxHeartbeats 2800000 in
theorem integral_model :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (σ : L →ₐ[K] ℂ) (B : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme B)
      (_ : ModuleObj (𝓞 E) B)
      (j : (Over.pullback (specMap (algebraMap (𝓞 L) L))).obj B ≅
        (Over.pullback (specMap (algebraMap K L))).obj X)
      (q : (Over.map (complexBase σ.toRingHom)).obj C ⟶ B),
      IsLinear (R := 𝓞 E) j.hom ∧ IsGroupBaseChange (R := 𝓞 E) _ q ∧
        SmoothOfRelativeDimension n B.hom := by
  have d := degree_of_range hi hr
  have rank : Module.finrank ℚ E = Module.finrank ℝ (Fin n → ℂ) := by
    rw [finrank_real_of_complex,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact d.symm
  have : NeZero n := ⟨by have := Module.finrank_pos (R := ℚ) (M := E); omega⟩
  have : IsSchemeTheoreticallyDominant (specMap K.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ K.val.injective
  have hx : SmoothOfRelativeDimension (Fintype.card (Fin n)) X.hom := by
    rw [Fintype.card_fin]
    exact relativeDimension_of_complex_fibre X hp.isPullback dim
  have good := good_at (fun i => (e i).toRingHom) u rank act hp hx
  obtain ⟨L,_,_,_,_,B,_,_,j,hj⟩ := exists_global_model_of_completed_models X good
  let σ : L →ₐ[K] ℂ := IsAlgClosed.lift
  let f := specMap (algebraMap K L)
  let g := specMap (algebraMap (𝓞 L) L)
  let b := specMap σ.toRingHom
  have bf : b ≫ f = specMap K.val.toRingHom := spMap_comp_eq σ.comp_algebraMap
  have bg : b ≫ g = complexBase σ.toRingHom :=
    (Spec.map_comp (ofHom (algebraMap (𝓞 L) L)) (ofHom σ.toRingHom)).symm
  obtain ⟨w,hw,_⟩ := factor_linear_base_change b f bf hp
  let : IsLinear (R := 𝓞 E) j.symm.hom := linear_inverse (O := 𝓞 E) j
  have ht := transport_linear_base_change hw j.symm
  have hv := isGroupBaseChange_counit (O := 𝓞 E) (A := B) g
  obtain ⟨q,hq,_⟩ := compose_linear_base_changes bg ht hv
  have : IsSchemeTheoreticallyDominant (complexBase σ.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ (Vacuum.IntegralSection.complexMap_injective σ.toRingHom)
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,σ,B,inferInstance,
    inferInstance,j,q,hj,hq,relativeDimension_of_complex_fibre B hq.isPullback dim⟩

include hi hr act in
omit [IsCMField E] in
set_option maxHeartbeats 1500000 in
theorem integral_type {L : Type} [Field L] [NumberField L] {σ : L →+* ℂ}
    {B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme B] [ModuleObj (𝓞 E) B]
    {q : (Over.map (complexBase σ)).obj C ⟶ B}
    (hq : IsGroupBaseChange (R := 𝓞 E) _ q) (sm : SmoothOfRelativeDimension n B.hom) :
    HasTangentType B σ S := by
  let W := (fibrePointEquiv hq).toAddMonoidHom.comp u.expMap
  have hu : ComplexLieType B σ e := by
    refine ⟨W,?_,?_⟩
    · have eq (z : Fin n → ℂ) : (W z).left = atGeneric (O := ℂ) u.expMap z ≫ q.left := by
        change (fibrePointEquiv hq (u.expMap z)).left = _
        rw [fibrePointEquiv_left]
        rfl
      rw [show (fun z => (W z).left) = _ from funext eq]
      exact u.isHolomorphicImmersionAt_of_isPullback hq.isPullback _
    · intro a z
      change fibrePointEquiv hq (u.expMap _) = a • fibrePointEquiv hq (u.expMap z)
      rw [show ((Matrix.diagonal fun i => e i a).mulVec z) = (fun i => e i a * z i) from
        funext (Matrix.mulVec_diagonal _ _),act]
      change (complexUnitIso σ).hom ≫ hq.pointEquiv (a • u.expMap z) =
        a • ((complexUnitIso σ).hom ≫ hq.pointEquiv (u.expMap z))
      rw [hq.pointEquiv.map_smul,ModuleObj.comp_smul]
  exact hu.tangent hi hr sm

include hp hi hr dim act in
set_option maxHeartbeats 1800000 in
theorem complex_height :
    IsComplexFaltingsHeight C (typeHeight S) ∧ complexFaltingsHeight C = typeHeight S := by
  obtain ⟨L,_,_,_,_,σ,B,_,_,_,q,_,hq,sm⟩ := integral_model hp hi hr dim u act
  have ht := integral_type hi hr u act hq sm
  have hh := (CMExponential.projective_complex (Vacuum.Refinement.fibre σ.toRingHom B)).hasHeight sm
  exact ⟨⟨L,inferInstance,inferInstance,σ.toRingHom,B,inferInstance,q,hh,hq.toInt,ht.height_eq⟩,
    (complexFaltingsHeight_eq σ.toRingHom hh hq.toInt).trans ht.height_eq⟩

end Colmez.Stable
