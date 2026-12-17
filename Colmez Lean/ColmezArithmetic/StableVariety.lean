import ColmezArithmetic.StableRealization
import ColmezArithmetic.YuanZhang

/-!
# Stable Faltings heights of CM abelian varieties

The height is computed on a good model after a finite extension of
the original number field. Existence for the given CM variety follows
from its algebraic tangent signature. Any good model computes the same
height, whether or not the model is supplied with the order action.
Only the Artin evaluation uses the averaged Colmez formula.
-/
noncomputable section
open New New.Arakelov New.Variety New.ModelDescent CategoryTheory
open AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {M : Type} [Field M] [NumberField M]
    {X : Over (Spec (of M))} [IsAbelianScheme X] {x y : ℝ}

/-- The value on an abelian scheme over a number ring whose generic
fibre is isomorphic as a group to the base change of the variety. -/
def IsStableVarietyHeight (X : Over (Spec (of M))) [IsAbelianScheme X] (x : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (φ : M →+* L)
    (B : Over (Spec (of (𝓞 L)))) (_ : IsAbelianScheme B)
    (k : (Over.pullback (specMap φ)).obj X ≅ (Over.pullback (genericBase L)).obj B),
    IsAdditive k.hom ∧ HasHeight B ∧ faltingsHeight B = x

set_option maxHeartbeats 1600000 in
theorem IsStableVarietyHeight.complex (h : IsStableVarietyHeight X x) (τ : M →+* ℂ) :
    let C := (Over.pullback (specMap τ)).obj X
    IsComplexFaltingsHeight C x ∧ complexFaltingsHeight C = x := by
  obtain ⟨L,_,_,φ,B,_,k,hk,hh,rfl⟩ := h
  obtain ⟨ρ,hρ⟩ := extend_mark τ.toRatAlgHom φ.toRatAlgHom
  have bf : specMap ρ.toRingHom ≫ specMap φ = specMap τ :=
    spMap_comp_eq (RingHom.ext (AlgHom.congr_fun hρ))
  obtain ⟨_,hu,_⟩ := factor_linear_base_change _ _ bf
    (isGroupBaseChange_counit (O := ℤ) (A := X) (specMap τ))
  obtain ⟨_,hv,_⟩ := isGroupBaseChange_of_pullback_addIso (genericBase L) k
  let : ModuleObj ℤ ((Over.pullback (specMap τ)).obj X) := New.instModuleObjInt
  let : ModuleObj ℤ ((Over.pullback (specMap φ)).obj X) := New.instModuleObjInt
  obtain ⟨q,hq,_⟩ := compose_linear_base_changes (specMap_comp_genericBase ρ.toRingHom) hu.toInt hv
  exact ⟨⟨L,inferInstance,inferInstance,ρ.toRingHom,B,inferInstance,q,hh,hq.toInt,rfl⟩,
    complexFaltingsHeight_eq ρ.toRingHom hh hq.toInt⟩

theorem IsStableVarietyHeight.unique (h : IsStableVarietyHeight X x)
    (h' : IsStableVarietyHeight X y) : x = y := by
  let τ := (IsAlgClosed.lift : M →ₐ[ℚ] ℂ).toRingHom
  exact (h.complex τ).2.symm.trans (h'.complex τ).2

/-- The unconverted height in the upstream metric. For a CM variety
of the indicated type, the next results provide an actual good model
and show that every complex embedding gives this value. -/
def varietyHeight (X : Over (Spec (of M))) [IsAbelianScheme X] : ℝ :=
  complexFaltingsHeight ((Over.pullback
    (specMap (IsAlgClosed.lift : M →ₐ[ℚ] ℂ).toRingHom)).obj X)

theorem IsStableVarietyHeight.eq (h : IsStableVarietyHeight X x) : varietyHeight X = x :=
  (h.complex _).2

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [ModuleObj (𝓞 E) X]
    {σ : M →+* ℂ} {S : EmbeddingType E} (h : HasVarietySignature X (specMap σ) S)
include h

theorem HasVarietySignature.stable : IsStableVarietyHeight X (typeHeight S) := by
  obtain ⟨L,_,_,φ,B,_,_,k,hk,hh,he⟩ := h.realization
  exact ⟨L,inferInstance,inferInstance,φ,B,inferInstance,k,hk.toIsAddMonHom,hh,he⟩

theorem HasVarietySignature.stable_iff :
    IsStableVarietyHeight X x ↔ x = typeHeight S :=
  ⟨fun h' => h'.unique h.stable,fun hx => hx.symm ▸ h.stable⟩

theorem HasVarietySignature.height_eq : varietyHeight X = typeHeight S := h.stable.eq

theorem HasVarietySignature.height_at (τ : M →+* ℂ) :
    complexFaltingsHeight ((Over.pullback (specMap τ)).obj X) = varietyHeight X :=
  (h.stable.complex τ).2.trans h.height_eq.symm

/-- Corollary on an arbitrary number-field abelian variety carrying
the full integral CM action, with the Colmez metric conversion. -/
theorem HasVarietySignature.colmez {K : Type} [Field K] [NumberField K] [IsCMField K]
    [IsGalois ℚ K] (avg : YuanZhang K) (ρ : E →ₐ[ℚ] K) (η : K →ₐ[ℚ] ℂ) :
    ((varietyHeight X - Module.finrank ℚ E / (4 : ℝ) * Real.log (2 * π) : ℝ) : ℂ) =
      -artinZ K 0 (total (splitType η S)) - conductor K (total (splitType η S)) / 2 := by
  rw [h.height_eq]
  change (stableFaltingsHeight S : ℂ) = artinHeightAt η S
  rw [artinHeightAt_eq_canonical ρ]
  exact ComponentPositive.height_of_mean (IsAlgClosed.lift : K →ₐ[ℚ] Qbar)
    (component_positive IsAlgClosed.lift) compatible_models ((yuanZhang_iff K).mp avg) ρ S

end Colmez
