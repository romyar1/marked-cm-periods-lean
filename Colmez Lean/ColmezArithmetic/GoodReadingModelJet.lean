import ColmezArithmetic.GoodModelRadius
import ColmezArithmetic.GoodReadingTangent

/-!
# Coordinate tangents for the chosen CM model at every finite place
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

open Local.Good Local.Ordinary Local.FrameReading Local.SeriesPoint HodgeChart
  New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries Tate.FormalInverse
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

/-- Period variables in the order of the marked embeddings. -/
def complexDirections (P : Matrix (Fin B.n) (Fin B.n) ℂ) :
    (I → ℂ) →ₗ[ℂ] (Fin B.n → ℂ) :=
  P.mulVecLin.comp (LinearEquiv.funCongrLeft ℂ ℂ (s.schemeAxes M B e)).symm.toLinearMap

omit [IsGalois ℚ K] in
theorem complex_primitive (σ : B.L →+* ℂ) (i : I) :
    σ ∘ (s.primitiveVector M B e i).val ∘ s.schemeAxes M B e = Pi.single i 1 := by
  funext j
  change σ ((Pi.single (s.schemeAxes M B e i) 1 : Fin B.n → B.L) (s.schemeAxes M B e j)) =
    (Pi.single i 1 : I → ℂ) j
  by_cases h : j = i
  · subst j
    simp
  simp [h]

omit [IsGalois ℚ K] in
theorem complex_jacobian (i : I) :
    (jac (s.modelParameters M B p ι e).u).map ξ.symm.toRingHom *ᵥ Pi.single i 1 =
      complexPlace p ι ξ ∘ (B.C.integralOrigin p ι).change (s.primitiveVector M B e i).val := by
  let D := s.lawExponential M B p ι e (B.C.groupLaw p ι)
  change (jac D.u).map ξ.symm.toRingHom *ᵥ Pi.single i 1 = _
  rw [D.tangent,← s.complex_primitive M B e (complexPlace p ι ξ)]
  exact transport_reorder (complexPlace p ι ξ)
    (chartChangeEquiv (B.C.integralOrigin p ι).w B.C.chart
      (B.C.integralOrigin p ι).chart (genDualBase_eq B.L)) (s.schemeAxes M B e)
        (s.primitiveVector M B e i).val

set_option maxHeartbeats 450000 in
omit [IsGalois ℚ K] in
theorem model_jet (f : (Fin B.n → ℂ) →+ (Over.mk
      (New.Arakelov.complexBase (complexPlace p ι ξ)) ⟶ B.C.A))
    {Λ : Submodule ℤ (Fin B.n → ℂ)} {P : Matrix (Fin B.n) (Fin B.n) ℂ} {κ : ℝ}
    (hf : IsPeriodDatumOn B.C.A B.C.z (complexPlace p ι ξ) f Λ P κ) (i : I) :
    IsJet (fun w => (f w).left) 0 (LinearMap.applyₗ (s.complexDirections M B e P (Pi.single i 1)))
      (specMap (Local.SeriesPoint.jet (RingHom.id ℂ) (Pi.single i 1)) ≫
        (transported ξ (s.modelParameters M B p ι e).zero
          (B.C.integralOrigin p ι).affine.universal).left) := by
  rw [transported_jet,s.complex_jacobian]
  have hdir :
      s.complexDirections M B e P (Pi.single i 1) =
        P.mulVec (complexPlace p ι ξ ∘ (s.primitiveVector M B e i).val) := by
    rw [← s.complex_primitive M B e (complexPlace p ι ξ)]
    let F := LinearEquiv.funCongrLeft ℂ ℂ (s.schemeAxes M B e)
    exact congrArg P.mulVec (F.symm_apply_apply
      (complexPlace p ι ξ ∘ (s.primitiveVector M B e i).val))
  rw [hdir]
  exact (B.C.integralOrigin p ι).complex_jet ξ f hf (s.primitiveVector M B e i).val

end Colmez.ChosenBottom.Stage
