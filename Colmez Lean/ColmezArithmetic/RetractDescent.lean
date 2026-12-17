import ColmezArithmetic.GraphBasis
import ColmezArithmetic.BostBaseChange

/-!
# Descending a projected period map

The linear map on the tangent space can mix coordinates with the
same character. Descent and projectivity are retained over any
sufficiently large field.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (U : CMExponential A e σ Λ) (p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))

def ProjectorOver (F : IntermediateField ℚ ℂ) [NumberField F] : Prop :=
  ∀ φ : L →+* F, F.val.toRingHom.comp φ = σ →
    ∃ f : fibre σ A ⟶ fibre σ A, (∀ z, U.fibreMap z ≫ f = U.fibreMap (p z)) ∧
      Realizes (A := A) (B := A) (projection σ A) (projection σ A) f φ F.val.toRingHom

set_option maxHeartbeats 1700000 in
theorem projector_over (hA : Projective (fibre σ A))
    (hL : ∀ z ∈ Λ, p z ∈ Λ) : OverFinite (U.ProjectorOver p) := by
  obtain ⟨I,hI,N,hn,hp⟩ := hA
  obtain ⟨f,⟨hf,he⟩,_⟩ := ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap
    U.uniform U.uniform p.toContinuousLinearMap hL hn hp hn hp
  have hc := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  obtain ⟨F,hF,h⟩ := Colmez.Graph.integral (A := A) (B := A) U.uniform U.uniform
    (IsGroupBaseChange.forgetAction _ _ hc) (IsGroupBaseChange.forgetAction _ _ hc) f
  exact ⟨F,hF,fun K _ hl φ hφ => ⟨f,he,h K hl φ hφ⟩⟩

variable {F : IntermediateField ℚ ℂ} [NumberField F] (φ : L →+* F)
    (W : CMExponential A e (F.val.toRingHom.comp φ) Λ)

set_option maxHeartbeats 1400000 in
theorem projective_over (hA : Projective (fibre (F.val.toRingHom.comp φ) A)) :
    Projective (fibre F.val.toRingHom (integralOver φ A)) := by
  have c := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase (F.val.toRingHom.comp φ))
  obtain ⟨_,hc,_⟩ := New.ModelDescent.factor_linear_base_change _ _
    (complexBase_comp_intBaseHom φ F.val.toRingHom) c
  exact Vacuum.projective_of_groupBaseChange hc hA

set_option maxHeartbeats 1700000 in
theorem projector_lift (h : W.ProjectorOver p F) :
    ∃ g : integralOver φ A ⟶ integralOver φ A, IsAdditive g ∧
      ∀ z, (W.baseChange φ F.val.toRingHom).u z ≫ g =
        (W.baseChange φ F.val.toRingHom).u (p z) := by
  let σ' := F.val.toRingHom
  obtain ⟨f,hf,g,a,hg,ha,he⟩ := h φ rfl
  refine ⟨g,hg,fun z => Over.OverMorphism.ext ?_⟩
  apply pullback.hom_ext
  · change (((W.baseChange φ σ').u z).left ≫ g.left) ≫ pullback.fst A.hom (intBaseHom φ) =
      ((W.baseChange φ σ').u (p z)).left ≫ pullback.fst A.hom (intBaseHom φ)
    have hu : (W.fibreMap z).left ≫ f.left = (W.fibreMap (p z)).left :=
      congrArg Over.Hom.left (hf z)
    refine (congrArg (fun w : Spec (of ℂ) ⟶ (integralOver φ A).left =>
      (w ≫ g.left) ≫ pullback.fst A.hom (intBaseHom φ)) (W.fibre_lift φ σ' ha z)).trans ?_
    refine Eq.trans ?_ (W.baseChange_point φ σ' (p z)).symm
    change (((W.fibreMap z).left ≫ a.left) ≫ g.left) ≫ pullback.fst A.hom (intBaseHom φ) =
      (W.u (p z)).left
    rw [Category.assoc,Category.assoc,he,← Category.assoc,hu,W.fibre_left]
  · exact (Over.w _).trans (Over.w _).symm

end Colmez.CMExponential
