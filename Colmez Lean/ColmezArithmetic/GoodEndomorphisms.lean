import ColmezArithmetic.GoodSimpleActions
import ColmezArithmetic.GoodRowColumns

/-!
# Nonterminal estimates from the original smooth CM endomorphisms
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
open Local.Good Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

/-- The original frame and section expansion with smooth local CM
actions. Only at fixed primes is a cotangent span required. -/
def EndomorphismData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (P : Parameters I T p.val)
      (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧ SmoothAddition P ∧
      ∀ i, ∃ (z : 𝓞 s.L) (ζ : ℂ_[p.val])
          (W : Matrix (Fin (s.rowHeight M B p ι e i)) T (valRingCp p.val)),
        z ∈ (s.localPlace M B p ι e i).asIdeal ∧ z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2 ∧
        s.MatrixRows M B p ι e P i (fun j => s.valueAt M B p ι (e j) z) ζ W) ∧
    (¬p.val ∣ a.Q → p.val ≤ Y x → SmoothAddition P ∧ s.ResidueActions M B p ι e P)

omit [IsGalois ℚ K] in
theorem rowData_of_endomorphisms (h : s.EndomorphismData M B p ι e L) :
    s.RowData M B p ι e L := by
  obtain ⟨T,hT,hD,P,U,hU,hF,hf,hg⟩ := h
  refine ⟨T,hT,P,U,hU,hF,?_,?_⟩
  · intro hp
    obtain ⟨hS,ha,hw⟩ := hf hp
    exact ⟨hS,ha,s.rowParameters_of_matrices M B p ι e P ha hw⟩
  intro hp hy
  obtain ⟨ha,hu⟩ := hg hp hy
  exact ⟨ha,s.unramifiedParameters_of_actions M B p ι e P hp ha hu⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def EndomorphismLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.EndomorphismData M B p ι e (d.L r))

theorem operatorLocalExpansion_of_endomorphisms
    (h : s.EndomorphismLocalExpansion M B p ι l D₀ z) :
    s.OperatorLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.rowData_of_endomorphisms M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def EndomorphismRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.EndomorphismLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem cartierRepresentatives_of_endomorphisms
    (h : s.EndomorphismRepresentatives M B l D₀ T₀ V σ₀) :
    s.CartierRepresentatives M B l D₀ T₀ V σ₀ := by
  apply s.cartierRepresentatives_of_operators M B l D₀ T₀ V σ₀
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.operatorLocalExpansion_of_endomorphisms M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
