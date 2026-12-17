import ColmezArithmetic.PeriodLattice
import ColmezArithmetic.BettiCycles

/-!
# Betti data from a pair of uniformizations

Choose a nonzero integral period on the first scheme. The normalized
dual vector is a rational period on the second scheme. The inverse
Jacobians convert these two vectors into the periods of the primitive
differentials used in the comparison formula.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM NumberField Module ERH.Colmez
open scoped Classical
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)

def CyclesAt (σ : B.L →+* ℂ) (v y : Fin B.n → ℂ) : Prop :=
  ∃ (e : (Fin B.n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.C.A))
    (e' : (Fin B.n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.D.A))
    (Λ : Submodule ℤ (Fin B.n → ℂ)) (_ : DiscreteTopology Λ),
    IsZLattice ℝ Λ ∧
    IsPeriodDatumOn B.C.A B.C.z σ e Λ (Matrix.diagonal (B.C.t σ)) (B.C.κ σ) ∧
    IsPeriodDatumOn B.D.A B.D.z σ e' ((hodgePeriodPairing (Fin B.n)).dualSubmodule Λ)
      (Matrix.diagonal (B.D.t σ)) (B.D.κ σ) ∧
    v ≠ 0 ∧ e v = 0 ∧ ∃ N : ℕ, 0 < N ∧ e' (N • y) = 0

theorem exists_cycles (h : B.Eigenchart) (σ : B.L →+* ℂ) :
    ∃ v y, B.CyclesAt σ v y ∧ ∀ x : E,
      hodgePeriodPairing (Fin B.n) y (fun i => B.labelAt σ i x * v i) =
        (Algebra.trace ℚ E x : ℝ) := by
  obtain ⟨e,e',Λ,hdisc,hΛ,he,he'⟩ := B.pair σ
  have hn : 0 < B.n := by
    have := finrank_pos (R := ℚ) (M := E)
    rw [← B.size] at this
    omega
  obtain ⟨v,hv,hi⟩ := period_coordinate Λ ⟨0,hn⟩
  have hne : v ≠ 0 := fun hz => hi (congrFun hz _)
  obtain ⟨hw,N,hN,hy⟩ := rational_dual_cycle (B.paired_labels σ)
    (B.stable_periods h σ e Λ he) hv hne
  refine ⟨v,traceGenerator v,⟨e,e',Λ,hdisc,hΛ,he,he',hne,?_,N,hN,?_⟩,hw⟩
  · obtain ⟨_,hk,_⟩ := he
    exact (hk _).mpr hv
  · obtain ⟨_,hk,_⟩ := he'
    exact (hk _).mpr hy

def Betti.IsRational {B : CMModel η Φ} (b : B.Betti) : Prop :=
  ∀ σ, B.CyclesAt σ (fun i => B.C.t σ i * b.w σ i) (fun i => B.D.t σ i * b.z σ i)

theorem exists_rational_betti (h : B.Eigenchart) : ∃ b : B.Betti, b.IsRational := by
  choose v y hc hw using B.exists_cycles h
  let w := fun σ i => v σ i / B.C.t σ i
  let z := fun σ i => y σ i / B.D.t σ i
  have hv (σ : B.L →+* ℂ) (i : Fin B.n) : B.C.t σ i * w σ i = v σ i :=
    mul_div_cancel₀ _ (B.C.regular σ i)
  have hy (σ : B.L →+* ℂ) (i : Fin B.n) : B.D.t σ i * z σ i = y σ i :=
    mul_div_cancel₀ _ (B.D.regular σ i)
  refine ⟨⟨w,z,fun σ x => ?_⟩,fun σ => ?_⟩
  · simpa only [hv,hy] using hw σ x
  · simpa only [hv,hy] using hc σ

end Colmez.CMModel
