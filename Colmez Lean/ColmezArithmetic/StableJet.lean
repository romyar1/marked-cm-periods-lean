/-
The lifting argument adapts Axiom Math c578e9b1,
New/Derivatives/Vacuum/CMTypeExponential.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.CanonicalProjective
import ColmezArithmetic.CanonicalSignatureAction
import Lib.Shimura.AbelianScheme.MarkedTangentCoordinates
import Lib.Shimura.Uniformisation.LieChartDerivative
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-!
# The algebraic tangent signature on a number-field variety

The characteristic polynomials are those of actual Lie coordinates
at the given complex point of the base. Projectivity is only used on
the complex fibre, where it is automatic. The derivative of the
exponential carries the analytic action to the specified matrices.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {D : Scheme.{0}} {X : Over D} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {s : Spec (of ℂ) ⟶ D}

/-- A chart at the identity with the characteristic polynomials of
the specified CM type, evaluated at the chosen complex embedding. -/
def HasVarietySignature (X : Over D) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (s : Spec (of ℂ) ⟶ D) (S : EmbeddingType E) : Prop :=
  ∃ n : ℕ, SmoothOfRelativeDimension n X.hom ∧
    ∃ (W : X.left.Opens) (z : Fin n → Γ(X.left,W))
      (m : 𝓞 E → Matrix (Fin n) (Fin n) ℂ), IsLieChart X s W z m ∧
        ∀ a : 𝓞 E, (m a).charpoly =
          ∏ τ : ↥S.val, (Polynomial.X - Polynomial.C (τ.val (a : E)))

set_option maxHeartbeats 1800000 in
theorem HasVarietySignature.uniformisation {C : Over (Spec (of ℂ))}
    [IsAbelianScheme C] [ModuleObj (𝓞 E) C] {p : (Over.map s).obj C ⟶ X}
    (h : HasVarietySignature X s S) (hp : IsGroupBaseChange (R := 𝓞 E) _ p) :
    ∃ (n : ℕ) (e : Fin n → E →ₐ[ℚ] ℂ) (u : Uniformisation C (Fin n → ℂ)),
      Function.Injective e ∧ Set.range e = S.val ∧ SmoothOfRelativeDimension n C.hom ∧
        ∀ (a : 𝓞 E) v, u.expMap (fun i => e i (a : E) * v i) = a • u.expMap v := by
  obtain ⟨n,hd,W,z,m,hz,hm⟩ := h
  have dim : SmoothOfRelativeDimension n C.hom := MorphismProperty.of_isPullback hp.isPullback hd
  obtain ⟨_,_,_,emb,_⟩ := exists_projective_system C
  obtain ⟨u⟩ := emb.nonempty_uniformisation dim
  have lift (a : 𝓞 E) : ∃ F : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ),
      ∀ v, u.expMap (F v) = a • u.expMap v := by
    simpa using u.universal ((IsAddMonHom.addMonoidHom (a • 𝟙 C) _).comp u.expMap)
      (by simpa only [atGeneric_eq] using! (u.immersive 0).1.comp_hom _)
  choose F hF using lift
  obtain ⟨T,_,hT⟩ := u.exists_lieChartDerivative hF hz hp (by simp)
  obtain ⟨Q,hQ⟩ := (Signature.charpoly_iff hz.tangentAction
    (fun τ : ↥S.val => τ.val) Subtype.val_injective).mp (fun a => by
      change (m a).mulVecLin.charpoly = _
      rw [Matrix.charpoly_mulVecLin,hm])
  have card : Fintype.card ↥S.val = n := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using Q.finrank_eq
  let b := (Fintype.equivFinOfCardEq card).symm
  let R := LinearEquiv.funCongrLeft ℂ ℂ b.symm
  let G := (R.trans (Q.trans T.symm)).toContinuousLinearEquiv
  refine ⟨n,fun i => (b i).val,u.ofLinearEquiv G,Subtype.val_injective.comp b.injective,
    ?_,dim,fun a v => ?_⟩
  · ext τ
    exact ⟨by rintro ⟨i,rfl⟩; exact (b i).property,
      fun hτ => ⟨b.symm ⟨τ,hτ⟩,congrArg Subtype.val (b.apply_symm_apply _)⟩⟩
  · change u.expMap (G _) = a • u.expMap (G v)
    rw [← hF]
    apply congrArg u.expMap
    apply T.injective
    have ht (w) : T (G w) = Q (R w) := T.apply_symm_apply _
    rw [ht,hT,ht]
    change Q (R _) = hz.tangentAction a (Q (R v))
    rw [← hQ]
    apply congrArg Q
    funext τ
    change (b (b.symm τ)).val (a : E) * v (b.symm τ) = τ.val (a : E) * v (b.symm τ)
    rw [b.apply_symm_apply]

end Colmez
