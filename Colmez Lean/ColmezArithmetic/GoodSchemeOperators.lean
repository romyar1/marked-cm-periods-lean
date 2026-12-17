import ColmezArithmetic.GoodSchemeExponential
import ColmezArithmetic.GoodDoubleAction

/-!
# The smooth CM actions from endomorphisms in scheme coordinates
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Ordinary Local.SmoothChart Tate.FormalInverse MvPowerSeries
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

namespace SchemeExponential
variable {s M B p ι e} (D : s.SchemeExponential M B p ι e)

/-- An integral expression for doubling, obtained directly from addition. -/
def doubling (i : Fin B.n) : MvPowerSeries (Fin B.n) (valRingCp p.val) :=
  ((mem_iff D.u D.zero).mp (SmoothAction.natural D.smooth 2 i)).choose

omit [IsGalois ℚ K] in
theorem doubling_spec (i : Fin B.n) : (seriesToCp (D.doubling i)).subst D.u =
    rescale (fun _ => (2 : ℂ_[p.val])) (D.u i) := by
  have h := ((mem_iff D.u D.zero).mp (SmoothAction.natural D.smooth 2 i)).choose_spec
  simp only [Nat.cast_ofNat] at h
  exact h

/-- The smooth formal endomorphism commutes with doubling, and in the
local scheme chart its differential agrees with the CM action on
the global lattice. No comparison of nonlinear terms in Lie coordinates
is required. -/
def Operator (z : 𝓞 s.L) : Prop :=
  ∃ F : Fin B.n → MvPowerSeries (Fin B.n) (valRingCp p.val),
    (∀ t, (F t).constantCoeff = 0) ∧
    (∀ t, (D.doubling t).subst F = (F t).subst D.doubling) ∧
    ∀ m : B.C.lattice, (jac F).map (valRingCp p.val).subtype *ᵥ
      B.C.originValue p ι (B.C.integralOrigin p ι) m =
        B.C.originValue p ι (B.C.integralOrigin p ι)
          (New.Colmez.latticeAction (fun k => integralLabel (B.φ.comp (B.τ k)))
            B.C.lattice B.frame.stable z m)

omit [IsGalois ℚ K] in
theorem formalOperator {z : 𝓞 s.L} (h : D.Operator z) :
    FormalOperator D.u (s.integerAction M B p ι e z) := by
  obtain ⟨F,hf,hc,he⟩ := h
  refine ⟨D.doubling,F,D.doubling_spec,hf,hc,?_⟩
  have hv (w : I → ℂ_[p.val]) : s.integerAction M B p ι e z * w =
      Matrix.diagonal (s.integerAction M B p ι e z) *ᵥ w := by
    funext i
    simp [Matrix.mulVec,Matrix.diagonal,dotProduct]
  ext t i
  have ha := he (s.primitiveVector M B e i)
  rw [← s.originJacobian_apply M B p ι e,← s.originJacobian_apply M B p ι e,
    s.embeddedTangent_action,hv,s.embedded_primitive,← D.tangent,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at ha
  exact congrFun ha t

omit [IsGalois ℚ K] in
theorem basisActions (h : ∀ i, D.Operator (RingOfIntegers.basis s.L i)) :
    s.BasisActions M B p ι e D.parameters := by
  obtain ⟨J,hj,hj'⟩ := D.inverse
  exact D.actions (fun i => FormalOperator.smooth (P := D.parameters)
    (D.formalOperator (h i)) hj hj')

end SchemeExponential
end Colmez.ChosenBottom.Stage
