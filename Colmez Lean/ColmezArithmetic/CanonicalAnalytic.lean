import ColmezArithmetic.CanonicalImmersion
import ColmezArithmetic.CanonicalScheme

/-!
# CM heights over an arbitrary field of definition

The field carrying the scheme may be unrelated to the normal closure
of the CM field. Only the given complex fibre and its complex action
occur in the definition. Passing to a common number field gives the
intrinsic algebraic presentation without changing the height.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] {n : ℕ} {Φ : EmbeddingType E} {h : ℝ}

/-- Faltings height realized by an abelian scheme with CM action of the
given complex type at one embedding of its field of definition. -/
def AnalyticHeight (Φ : EmbeddingType E) (h : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : L →+* ℂ) (n : ℕ)
    (e : Fin n → E →ₐ[ℚ] ℂ) (A : Over (Spec (of (𝓞 L))))
    (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A),
    Function.Injective e ∧ Set.range e = Φ.val ∧ SmoothOfRelativeDimension n A.hom ∧
    ComplexLieType A σ e ∧ CMExponential.Projective (fibre σ A) ∧ h = faltingsHeight A

set_option maxHeartbeats 1200000 in
theorem IntrinsicHeight.analytic (hs : IntrinsicHeight Φ h) : AnalyticHeight Φ h := by
  obtain ⟨T,hT,hN,σ,r,e,hi,hr,ha⟩ := hs
  obtain ⟨A,hA,act,Λ,hU,hX,rfl⟩ := ha.uniform
  obtain ⟨U⟩ := hU σ.toRingHom
  have hj : Function.Injective (fun i => σ.comp (e i)) :=
    fun _ _ he => hi (AlgHom.ext fun x => σ.injective (AlgHom.congr_fun he x))
  exact ⟨T,hT,hN,σ.toRingHom,r,_,A,hA,act,hj,hr,U.dimension,
    ⟨U.u,U.immersion,U.action⟩,hX _,rfl⟩

section
variable {F : IntermediateField ℚ ℂ} [NumberField F]
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2100000 in
theorem atType_of_lifted_action (φ : L →+* F) (e : Fin n → E →ₐ[ℚ] F)
    (hi : Function.Injective e) (sm : SmoothOfRelativeDimension n A.hom)
    (hu : ComplexLieType A (F.val.toRingHom.comp φ) (fun i => F.val.comp (e i)))
    (hA : CMExponential.Projective (fibre (F.val.toRingHom.comp φ) A)) :
    AtType e (faltingsHeight A) := by
  let := φ.toAlgebra
  let b := intBase L F
  have hx := isGroupBaseChange_counit (O := 𝓞 E) (A := A) b
  have hs : SmoothOfRelativeDimension n ((Over.pullback b).obj A).hom :=
    MorphismProperty.of_isPullback hx.isPullback sm
  obtain ⟨V,z,hz⟩ := diagonal_chart hs hi (ComplexLieType.extend φ F.val.toRingHom e hu)
  refine ⟨(Over.pullback b).obj A,_,_,V,z,F.val.toRingHom,hs,hz,
    CMExponential.projective_over φ hA,?_⟩
  exact ((hA.hasHeight sm).baseChange hx.toInt).2.symm

end

set_option maxHeartbeats 1350000 in
theorem AnalyticHeight.intrinsic (hs : AnalyticHeight Φ h) : IntrinsicHeight Φ h := by
  obtain ⟨T,hT,hN,σ,r,e,A,hA,act,hi,hr,sm,hu,hX,rfl⟩ := hs
  obtain ⟨F,hF,φ,hφ,he⟩ :=
    (OverFinite.all (fun i => OverFinite.contains (e i))).with_embedding σ
  choose f hf using he
  have hj : Function.Injective f := by
    intro i j hij
    apply hi
    rw [← hf i,← hf j,hij]
  have ht : (fun i => F.val.comp (f i)) = e := funext hf
  refine ⟨F,_,hF,F.val,r,f,hj,by rw [ht,hr],atType_of_lifted_action φ f hj sm ?_ ?_⟩
  · rwa [hφ,ht]
  · rwa [hφ]

theorem analyticHeight_iff_intrinsic (Φ : EmbeddingType E) (h : ℝ) :
    AnalyticHeight Φ h ↔ IntrinsicHeight Φ h :=
  ⟨AnalyticHeight.intrinsic,IntrinsicHeight.analytic⟩

theorem analyticHeight_iff_canonical (Φ : EmbeddingType E) (h : ℝ) :
    AnalyticHeight Φ h ↔ SchemeHeight (galoisClosureC E).val Φ h :=
  (analyticHeight_iff_intrinsic Φ h).trans (intrinsicHeight_iff_canonical Φ h)

theorem analyticHeight_iff_schemeHeight [IsGalois ℚ K] (ρ : E →ₐ[ℚ] K)
    (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (h : ℝ) :
    AnalyticHeight Φ h ↔ SchemeHeight ι Φ h :=
  (analyticHeight_iff_intrinsic Φ h).trans (intrinsicHeight_iff_schemeHeight ρ ι Φ h)

end Colmez
