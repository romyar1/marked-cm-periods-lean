import ColmezArithmetic.OrdinarySections

/-!
# The local expansion directly from smooth geometric comparisons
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

/-- At all nonfixed primes the input concerns only smooth frames
and section expansions. No differential ring or derivative
integrality is required from the caller. -/
def SmoothLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    (p.val ∣ a.Q → ∀ r, s.FixedDisc M B p ι e (d.L r) D₀) ∧
    (∀ hp : ¬p.val ∣ a.Q, (∀ r, s.OrdinaryData M B p ι e (d.L r)) ∧
      (p.val ≤ Y x → ∀ r, s.GoodFrame M B p ι e (d.L r) hp))

theorem localExpansion_of_smooth (h : s.SmoothLocalExpansion M B p ι l D₀ z) :
    s.LocalExpansion M B p ι l D₀ z := by
  obtain ⟨d, e, hq, hd, hg⟩ := h
  exact ⟨d, e, hq, hd, fun hp =>
    ⟨fun r => s.ordinary_family M B p ι hp e (d.L r) ((hg hp).1 r), (hg hp).2⟩⟩

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

/-- Paired representatives for the stronger geometric input. -/
def SmoothRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.SmoothLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem localRepresentatives_of_smooth (h : s.SmoothRepresentatives M B l D₀ T₀ V σ₀) :
    s.LocalRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U, hU, hu⟩ := h p hp ι
  exact ⟨U, hU, fun ρ hρ i j => s.localExpansion_of_smooth M B p ρ l D₀ (hu ρ hρ i j)⟩

end Colmez.ChosenBottom.Stage
