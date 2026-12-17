import ColmezArithmetic.GoodUnified

/-!
# Unscaled representatives for the nonterminal local geometry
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

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

/-- One local chain and one smooth frame per family, at every prime. -/
def UnscaledLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.UnscaledData M B p ι e (d.L r))

theorem cartierLocalExpansion_of_unscaled (h : s.UnscaledLocalExpansion M B p ι l D₀ z) :
    s.CartierLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  refine ⟨d,e,hq,fun hp r => s.fixedGeometry_of_unscaled M B p ι e _ hp (hg r),fun hp => ?_⟩
  have hc := fun r => s.goodGeometry_of_unscaled M B p ι e _ hp (hg r)
  exact ⟨fun r => (hc r).1,fun hy r => (hc r).2 hy⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def UnscaledRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.UnscaledLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem cartierRepresentatives_of_unscaled (h : s.UnscaledRepresentatives M B l D₀ T₀ V σ₀) :
    s.CartierRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.cartierLocalExpansion_of_unscaled M B p ρ l D₀ (hu ρ hρ i j)⟩

end Colmez.ChosenBottom.Stage
