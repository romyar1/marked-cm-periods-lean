import ColmezArithmetic.CanonicalProjective
import New.Derivatives.Vacuum.FibrePeriodNormalised
import Lib.CM.Colmez.PeriodAction

/-!
# The exponential intertwines the tangent action

On one complex fibre normalize the derivative in an arbitrary generic
chart to the identity. The universal property of the exponential lifts
every algebraic endomorphism to a linear transformation. Its derivative
in the chart determines that transformation. Conversely differentiating
an equivariant immersion gives the conjugating linear equivalence.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {σ : L →+* ℂ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    {m : 𝓞 E → Matrix (Fin n) (Fin n) (of L)} {e : Fin n → E →ₐ[ℚ] ℂ}

/-- A diagonalizing isomorphism for the action on tangent coordinates. -/
def TangentBasis (σ : L →+* ℂ) (m : 𝓞 E → Matrix (Fin n) (Fin n) (of L))
    (e : Fin n → E →ₐ[ℚ] ℂ) : Prop :=
  ∃ F : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ (a : 𝓞 E) (v : Fin n → ℂ),
    F ((Matrix.diagonal fun i => e i a).mulVec v) = ((m a).map σ).mulVec (F v)

variable (hz : IsLieChart A (genericBase L) V z m)

include hz in
omit [NumberField E] in
set_option maxHeartbeats 1800000 in
theorem exists_tangent_exponential (σ : L →+* ℂ) (sm : SmoothOfRelativeDimension n A.hom) :
    ∃ u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A),
      IsHolomorphicImmersionAt (fun v => (u v).left) 0 ∧
      ∀ (a : 𝓞 E) v, u (((m a).map σ).mulVec v) = a • u v := by
  obtain ⟨J,_,N,hn,_⟩ := CMExponential.projective_complex (fibre σ A)
  let p := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  have hs : SmoothOfRelativeDimension n (fibre σ A).hom :=
    MorphismProperty.of_isPullback p.isPullback sm
  obtain ⟨w⟩ := hn.nonempty_uniformisation hs
  obtain ⟨v,κ,_,hv⟩ := exists_uniformisation_periodMatrix_one hz p w
  let u := (fibrePointEquiv p).toAddMonoidHom.comp v.expMap
  obtain ⟨_,_,_,hh,_,_,hder,_,hu⟩ := hv
  refine ⟨u,⟨hh 0,?_⟩,?_⟩
  · intro x hx
    have hin : LandsIn (u 0).left V := by
      rw [map_zero]
      exact hz.zero_landsIn (specMap_comp_genericBase σ)
    funext i
    have h := hder x i
    rw [Matrix.one_mulVec] at h
    exact h.symm.trans (isFirstOrderConst_iff.mp hx V (z i) hin)
  · intro a x
    let γ := (IsAddMonHom.addMonoidHom (a • 𝟙 A) _).comp u
    have hhγ : HolomorphicAt (fun v => (γ v).left) 0 := (hh 0).comp_hom (a • 𝟙 A).left
    obtain ⟨F,hF⟩ := hu γ hhγ
    let R := LinearMap.toMatrix' F.toLinearMap
    have hR (y) : u (R.mulVec y) = a • u y := by
      rw [show R.mulVec y = F y from LinearMap.toMatrix'_mulVec _ _]
      exact (hF y).trans (smul_eq_comp_smul_id a (u y)).symm
    have he := mul_eq_mul_of_equivariant hz σ u (hh 0) (Pm := 1) (by simp) hder a R hR
    rw [Matrix.mul_one, Matrix.one_mul] at he
    rw [← he,hR]

include hz in
set_option maxHeartbeats 1100000 in
theorem TangentBasis.complexLieType (sm : SmoothOfRelativeDimension n A.hom)
    (h : TangentBasis σ m e) : ComplexLieType A σ e := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨u,hi,ha⟩ := exists_tangent_exponential hz σ sm
  let f := F.toContinuousLinearEquiv.toContinuousLinearMap
  have hi' : IsHolomorphicImmersionAt (fun v => (u v).left) (f 0) := by rwa [map_zero]
  refine ⟨u.comp F.toAddEquiv.toAddMonoidHom,⟨hi'.1.comp (f.analyticAt _),?_⟩,?_⟩
  · intro v hv
    apply F.injective
    rw [map_zero]
    exact hi'.2 (f v) ((isJet_comp_iff f.hasFDerivAt hi'.1).mp hv)
  · intro a v
    exact (congrArg u (hF a v)).trans (ha a _)

include hz in
set_option maxHeartbeats 1100000 in
theorem ComplexLieType.basis (h : ComplexLieType A σ e) : TangentBasis σ m e := by
  obtain ⟨u,hi,ha⟩ := h
  refine ⟨LinearEquiv.ofInjectiveEndo (chartDeriv z σ u) (chartDeriv_injective hz σ u hi),?_⟩
  intro a v
  let R := Matrix.toLin' (Matrix.diagonal fun i => e i a)
  exact fderiv_chart_of_equivariant hz σ u hi.1 a R.toContinuousLinearMap
    (fun x => by simpa [R] using ha a x) v

end Colmez
