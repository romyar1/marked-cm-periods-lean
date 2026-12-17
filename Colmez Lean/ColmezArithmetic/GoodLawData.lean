import ColmezArithmetic.GoodLawOperators
import ColmezArithmetic.GoodSchemeData

/-!
# The local expansions in an integral formal group law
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


def LawData : Prop :=
  ∃ (H : IntegralLaw (Fin B.n) p.val) (U : MvPowerSeries I ℂ_[p.val]),
    let P := (s.lawExponential M B p ι e H).parameters
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q ∨ p.val ≤ Y x → ∀ i,
      s.LawOperator M B p ι H (RingOfIntegers.basis s.L i)) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U)

omit [IsGalois ℚ K] in
theorem schemeData_of_law (h : s.LawData M B p ι e L) :
    s.SchemeData M B p ι e L := by
  obtain ⟨H,U,h⟩ := h
  let D := s.lawExponential M B p ι e H
  exact ⟨Fin B.n,inferInstance,inferInstance,D.parameters,U,h.1,h.2.1,
    fun hp => ⟨D.smooth,s.basisActions_of_law M B p ι H e (h.2.2.1 hp)⟩,
    fun hp => ⟨h.2.2.2 hp,D.chart⟩⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def LawLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.LawData M B p ι e (d.L r))

theorem schemeLocalExpansion_of_law
    (h : s.LawLocalExpansion M B p ι l D₀ z) :
    s.SchemeLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.schemeData_of_law M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def LawRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.LawLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem schemeRepresentatives_of_law
    (h : s.LawRepresentatives M B l D₀ T₀ V σ₀) :
    s.SchemeRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.schemeLocalExpansion_of_law M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
