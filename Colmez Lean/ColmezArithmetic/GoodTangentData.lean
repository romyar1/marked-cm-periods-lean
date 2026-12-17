import ColmezArithmetic.GoodTangentChart

/-!
# Fixed-prime smooth data from an integral tangent chart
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
open Local.Good Local.Ordinary MvPowerSeries Tate.FormalInverse

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

def TangentData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (P : Parameters I T p.val)
      (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q ∨ p.val ≤ Y x → SmoothAddition P ∧ s.BasisActions M B p ι e P) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧
      s.TangentChart M B p ι e P)

omit [IsGalois ℚ K] in
theorem jacobianData_of_tangent (h : s.TangentData M B p ι e L) :
    s.JacobianData M B p ι e L := by
  obtain ⟨T,hT,hD,P,U,hU,hF,hg,hf⟩ := h
  refine ⟨T,hT,hD,P,U,hU,hF,hg,fun hp => ?_⟩
  exact ⟨(hf hp).1,s.integralJacobian_of_tangentChart M B p ι e P (hg (.inl hp)).2 (hf hp).2⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def TangentLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.TangentData M B p ι e (d.L r))

theorem jacobianLocalExpansion_of_tangent
    (h : s.TangentLocalExpansion M B p ι l D₀ z) :
    s.JacobianLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.jacobianData_of_tangent M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def TangentRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.TangentLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem jacobianRepresentatives_of_tangent
    (h : s.TangentRepresentatives M B l D₀ T₀ V σ₀) :
    s.JacobianRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.jacobianLocalExpansion_of_tangent M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
