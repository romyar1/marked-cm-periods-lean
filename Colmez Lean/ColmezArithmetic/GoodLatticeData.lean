import ColmezArithmetic.GoodRamifiedSpan
import ColmezArithmetic.GoodFrameTransfer

/-!
# Fixed-prime smooth data from the given global Lie frame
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

omit [IsGalois ℚ K] in
theorem ramifiedSpans_of_lattice {T : Type} [Fintype T] [DecidableEq T]
    (P : Parameters I T p.val) (ha : SmoothAddition P) (hb : s.BasisActions M B p ι e P)
    (h : FrameComparison B.frame (residueEmbedding p ι _ rfl) (jac P.u) (s.integerAction M B p ι e)) :
    s.RamifiedSpans M B p ι e P :=
  s.ramifiedSpans_of_cyclic M B p ι e P
    (cyclicDifferential_of_frame B.frame (residueEmbedding p ι _ rfl)
      (s.integerAction M B p ι e) B.C.fg P h (s.integerActions_of_basis M B p ι e P ha hb).action)

/-- Compare the smooth chart of the local factor with the cotangent
of the global model after extending the residue field. The cyclic
action is obtained from the integral Lie frame of that same model. -/
def LatticeData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (P : Parameters I T p.val)
      (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q ∨ p.val ≤ Y x → SmoothAddition P ∧ s.BasisActions M B p ι e P) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧
      FrameComparison B.frame (residueEmbedding p ι _ rfl) (jac P.u) (s.integerAction M B p ι e))

omit [IsGalois ℚ K] in
theorem integerData_of_lattice (h : s.LatticeData M B p ι e L) :
    s.IntegerData M B p ι e L := by
  obtain ⟨T,hT,hD,P,U,hU,hF,hg,hf⟩ := h
  refine ⟨T,hT,hD,P,U,hU,hF,hg,fun hp => ?_⟩
  obtain ⟨ha,hb⟩ := hg (.inl hp)
  exact ⟨(hf hp).1,s.ramifiedSpans_of_lattice M B p ι e P ha hb (hf hp).2⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def LatticeLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.LatticeData M B p ι e (d.L r))

theorem integerLocalExpansion_of_lattice
    (h : s.LatticeLocalExpansion M B p ι l D₀ z) :
    s.IntegerLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.integerData_of_lattice M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def LatticeRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.LatticeLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem integerRepresentatives_of_lattice
    (h : s.LatticeRepresentatives M B l D₀ T₀ V σ₀) :
    s.IntegerRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.integerLocalExpansion_of_lattice M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
