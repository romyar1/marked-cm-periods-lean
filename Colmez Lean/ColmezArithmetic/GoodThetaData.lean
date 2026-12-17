import ColmezArithmetic.GoodModelData
import ColmezArithmetic.GoodModelSimilitudes

/-!
# The remaining theta comparisons on the CM model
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

/-- The remaining local data concern the theta frame, its translates and
the multiplication comparison in residue characteristic two. -/
def ThetaData : Prop :=
  ∃ U : MvPowerSeries I ℂ_[p.val],
    let P := s.modelParameters M B p ι e
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
      (p.val = 2 → s.SmoothSimilitudes M B p ι e P U)

omit [IsGalois ℚ K] in
theorem modelData_of_theta (hB : B.Eigenchart) (h : s.ThetaData M B p ι e L) :
    s.ModelData M B p ι e L := by
  obtain ⟨U,h⟩ := h
  refine ⟨U,h.1,h.2.1,fun _ => ?_⟩
  by_cases hp : p.val = 2
  · exact h.2.2 hp
  exact s.modelSimilitudes M B p ι e hB hp h.1

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def ThetaLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.ThetaData M B p ι e (d.L r))

theorem modelLocalExpansion_of_theta
    (hB : B.Eigenchart) (h : s.ThetaLocalExpansion M B p ι l D₀ z) :
    s.ModelLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.modelData_of_theta M B p ι e _ hB (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def ThetaRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.ThetaLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem modelRepresentatives_of_theta
    (hB : B.Eigenchart) (h : s.ThetaRepresentatives M B l D₀ T₀ V σ₀) :
    s.ModelRepresentatives M B l D₀ T₀ V σ₀ := by
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.modelLocalExpansion_of_theta M B p ρ l D₀ hB (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
