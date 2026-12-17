import ColmezArithmetic.WeylStackGram

/-!
# A rational translation matrix over the chosen normal field

We descend the Gram identity along one complex embedding, where
the rational unitary action preserves the contravariant Weyl form
by Axiom Math's gramForm_map_weightRep.
-/
noncomputable section
open New NumberField Matrix ComplexConjugate
open scoped Classical Matrix
namespace Colmez.Arch
variable {E n L : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Field L] (σ : L →+* ℂ) (η : InfinitePlace E → E →+* L)
    (hη : ∀ t, σ.comp (η t) = New.Φ t)
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (γ : U (stdSpace E n).J)

def translateMatrix : Matrix (WeylIndex n κ) (WeylIndex n κ) L :=
  weylRep κ e (fun t => GeneralLinearGroup.map ((η t).comp conj) γ)

include hη in
theorem translate_complex (u : WeylIndex n κ → ℂ) :
    (translateMatrix η κ e γ).map σ *ᵥ u = (stdSpace E n).weightRep κ e γ u := by
  rw [translateMatrix,← weylRep_map,stdSpace_weightRep_apply]
  refine congrArg (fun g => weylRep κ e g *ᵥ u) (funext fun t => ?_)
  rw [← hη t]
  rfl

variable [NumberField L] [IsGalois ℚ L]

include hη in
theorem translate_gram :
    ((translateMatrix η κ e γ).map (conjugateAt σ))ᵀ * weylGramOver *
      translateMatrix η κ e γ = weylGramOver := by
  let W := translateMatrix η κ e γ
  have hu (i j : WeylIndex n κ) :
      gramForm (W.map σ *ᵥ Pi.single i 1) (W.map σ *ᵥ Pi.single j 1) =
        gramForm (Pi.single i 1) (Pi.single j 1) := by
    rw [translate_complex σ η hη,translate_complex σ η hη]
    exact gramForm_map_weightRep (e := e) (RingHom.id ℂ) γ _ _
  ext i j
  apply σ.injective
  have h := hu i j
  simp only [gramForm_apply,mulVec_single_one] at h
  rw [Matrix.mul_assoc]
  simpa [W,Matrix.mul_apply,weylGramOver,conjugateAt_spec,mulVec,dotProduct,
    Pi.single_apply,ite_mul,mul_ite] using h

end Colmez.Arch
