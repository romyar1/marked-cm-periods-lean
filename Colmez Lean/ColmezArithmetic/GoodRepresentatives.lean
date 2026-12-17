import ColmezArithmetic.GoodWildInput
import ColmezArithmetic.GoodPredecessor
import ColmezArithmetic.GoodUnifiedColumns

/-!
# Nonterminal representatives from the original row and logarithm charts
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
open Local.Good Local.Ordinary Local.Fixed MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

/-- Original smooth frame and theta translates, a row chart at
the fixed primes, and one Frobenius equation at each marked
coordinate of the good primes below the cutoff. -/
def RowSource : Prop :=
  ∃ (T : Type) (_ : Fintype T) (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧
      SmoothAddition P ∧ s.RowParameters M B p ι e P) ∧
    (¬p.val ∣ a.Q → p.val ≤ Y x →
      ∃ A H : I → MvPowerSeries I ℂ_[p.val], (∀ i, (A i).constantCoeff = 0) ∧
        (∀ i, (X i + H i).subst A = X i) ∧
        PredecessorLog (s.markedStep M B p ι e) H ∧
        ∀ j, ∃ G : MvPowerSeries I ℂ_[p.val], Integral G ∧ P.u j = G.subst A)

omit [IsGalois ℚ K] in
theorem unscaledData_of_rowSource (h : s.RowSource M B p ι e L) :
    s.UnscaledData M B p ι e L := by
  obtain ⟨T,hT,P,U,hU,hF,hf,hg⟩ := h
  refine s.unscaledData_of_rows M B p ι e P U hU hF hf ?_
  intro hp hy
  obtain ⟨A,H,ha,he,hH,hu⟩ := hg hp hy
  exact s.markedParameters_of_recursion M B p ι e ha he hH hu

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

/-- One expansion using row coordinates at all nonterminal primes. -/
def RowLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.RowSource M B p ι e (d.L r))

theorem unscaledLocalExpansion_of_rows (h : s.RowLocalExpansion M B p ι l D₀ z) :
    s.UnscaledLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.unscaledData_of_rowSource M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def RowRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.RowLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem unscaledRepresentatives_of_rows (h : s.RowRepresentatives M B l D₀ T₀ V σ₀) :
    s.UnscaledRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.unscaledLocalExpansion_of_rows M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
