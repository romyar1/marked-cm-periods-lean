import ColmezArithmetic.FixedDisc

/-!
# Nonterminal columns from translated sections and frame comparisons
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open scoped Matrix

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

/-- The fixed-prime part now uses the Cartier radii and geometric
comparison identities on the original disc. -/
def FramedLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    (p.val ∣ a.Q → ∀ r, s.FixedData M B p ι e (d.L r) D₀) ∧
    (∀ hp : ¬p.val ∣ a.Q, (∀ r, s.OrdinaryData M B p ι e (d.L r)) ∧
      (p.val ≤ Y x → ∀ r, s.GoodFrame M B p ι e (d.L r) hp))

theorem localExpansion_of_framed (h : s.FramedLocalExpansion M B p ι l D₀ z) :
    s.LocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hd,hg⟩ := h
  exact s.localExpansion_of_smooth M B p ι l D₀
    ⟨d,e,hq,fun hp r => s.fixedDisc_of_data M B p ι e (d.L r) D₀ (hd hp r),hg⟩

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def FramedRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.FramedLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem localRepresentatives_of_framed (h : s.FramedRepresentatives M B l D₀ T₀ V σ₀) :
    s.LocalRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U, hU, hu⟩ := h p hp ι
  exact ⟨U, hU, fun ρ hρ i j => s.localExpansion_of_framed M B p ρ l D₀ (hu ρ hρ i j)⟩

end Colmez.ChosenBottom.Stage
