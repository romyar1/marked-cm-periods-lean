import ColmezArithmetic.LocalStage

/-!
# The nonterminal column estimates in the actual evaluation window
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

variable [IsGalois ℚ B.L] (l : s.Levels) (D₀ : Budget a)
    {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

/-- At each finite embedding choose a single isometry of the integral
tensor Gram form. The expansion is required at that embedding and its
conjugate, in the same representatives. -/
def LocalRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.LocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

/-- This conclusion is the localColumns field of Stage.Columns. The
fraction, error, terminal exception, and matrix arguments are the
ones in that field, with no extra numerical estimate as input. -/
theorem localColumns_of_expansions (hx : LocalRange a.Q x)
    (h : s.LocalRepresentatives M B l D₀ T₀ V σ₀) :
    ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      (∀ i j, EntryEstimate (s.stageWindow l D₀) p
        (s.fraction M B p (ι.comp (conjugateAt σ₀))) (entryLoss a.Q D₀.n x s.f D₀.c p.val)
        (ι (conjugateAt σ₀ ((U * V) i j)))) ∧
      (∀ i j, EntryEstimate (s.stageWindow l D₀) p
        (s.fraction M B p ι) (entryLoss a.Q D₀.n x s.f D₀.c p.val) (ι ((U * V) i j))) := by
  intro p hp ι
  obtain ⟨U, hU, hu⟩ := h p hp ι
  refine ⟨U, hU, fun i j => ?_, fun i j => ?_⟩
  · exact s.local_estimate M B p (ι.comp (conjugateAt σ₀)) l D₀ hx (hu _ (.inr rfl) i j)
  · exact s.local_estimate M B p ι l D₀ hx (hu _ (.inl rfl) i j)

end Colmez.ChosenBottom.Stage
