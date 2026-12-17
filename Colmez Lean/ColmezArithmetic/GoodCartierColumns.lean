import ColmezArithmetic.GoodCartier

/-!
# One cubical frame per good-prime family at the representative interface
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

def CartierLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧
    (p.val ∣ a.Q → ∀ r, s.FixedGeometry M B p ι e (d.L r)) ∧
    (¬p.val ∣ a.Q → (∀ r, s.OrdinaryData M B p ι e (d.L r)) ∧
      (p.val ≤ Y x → ∀ r, s.CartierData M B p ι e (d.L r)))

theorem primitiveLocalExpansion_of_cartier (h : s.CartierLocalExpansion M B p ι l D₀ z) :
    s.PrimitiveLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hd,hg⟩ := h
  exact ⟨d,e,hq,hd,fun hp => ⟨(hg hp).1, fun hY r =>
    s.primitiveData_of_cartier M B p ι e (d.L r) ((hg hp).2 hY r)⟩⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def CartierRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.CartierLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem primitiveRepresentatives_of_cartier (h : s.CartierRepresentatives M B l D₀ T₀ V σ₀) :
    s.PrimitiveRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U, hU, hu⟩ := h p hp ι
  exact ⟨U, hU, fun ρ hρ i j =>
    s.primitiveLocalExpansion_of_cartier M B p ρ l D₀ (hu ρ hρ i j)⟩

end Colmez.ChosenBottom.Stage
