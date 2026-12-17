import ColmezArithmetic.GoodReadingModelJet
import ColmezArithmetic.GoodReadingModelPoint
import ColmezArithmetic.GoodReadingAxes
import ColmezArithmetic.GoodReadingField

/-!
# The actual complex Taylor arc of the integral model exponential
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

open Local.FrameReading HodgeChart New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat
  MvPowerSeries Vacuum

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (ξ : ℂ ≃+* ℂ_[p.val])

set_option maxHeartbeats 500000 in
omit [IsGalois ℚ K] in
theorem model_taylor (σ : B.L →+* ℂ) (hξ : complexPlace p ι ξ = σ)
    (f : (Fin B.n → ℂ) →+ (Over.mk (New.Arakelov.complexBase σ) ⟶ B.C.A))
    {Λ : Submodule ℤ (Fin B.n → ℂ)} {P : Matrix (Fin B.n) (Fin B.n) ℂ} {κ : ℝ}
    (hf : IsPeriodDatumOn B.C.A B.C.z σ f Λ P κ) (v : I → ℂ) :
    IsTaylorArc (fun z : ℂ => (f (z • s.complexDirections M B e P v)).left)
      (specMap (rayMap v) ≫ s.modelPoint M B p ι e ξ) := by
  subst σ
  have h₀ : specMap constantCoeff ≫ s.modelPoint M B p ι e ξ = (f 0).left := by
    rw [map_zero]
    exact s.model_center M B p ι e ξ
  have hh : HolomorphicAt (fun w => (f w).left) 0 := by
    obtain ⟨_,_,_,hh,_⟩ := hf
    exact hh 0
  have hq := s.model_lands M B p ι e ξ
  refine taylor_of_axes f (s.complexDirections M B e P) (s.modelPoint M B p ι e ξ)
    B.C.sm hh (s.model_base M B p ι e ξ) (s.model_double M B p ι e ξ)
    (B.C.integralOrigin p ι).affine.affine ?_ hq h₀ (s.model_jet M B p ι e ξ f hf) v
  rw [← h₀]
  exact hq.comp (specMap constantCoeff)

omit [IsGalois ℚ K] in
theorem exists_place (σ : B.L →+* ℂ) :
    ∃ ξ : ℂ ≃+* ℂ_[p.val], complexPlace p ι ξ = σ := by
  obtain ⟨ξ,hξ⟩ := exists_comparison σ ι
  refine ⟨ξ,RingHom.ext (fun y => ?_)⟩
  exact ξ.symm_apply_eq.mpr (hξ y).symm

end Colmez.ChosenBottom.Stage
