import ColmezArithmetic.GoodBasisAction
import ColmezArithmetic.GoodEndomorphisms

/-!
# Nonterminal estimates from an integral basis of the CM ring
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

/-- The remaining linear condition at the fixed primes. Each L
witnesses the integral generation of a projected cotangent lattice
by one row generator and its uniformizer iterates. -/
def RamifiedSpans {T : Type} [Fintype T] (P : Parameters I T p.val) : Prop :=
  ∀ i, ∃ (z : 𝓞 s.L) (ζ : ℂ_[p.val])
      (W : Matrix (Fin (s.rowHeight M B p ι e i)) T (valRingCp p.val))
      (L' : Matrix T (s.RowCoordinates M B p ι e i) (valRingCp p.val)),
    z ∈ (s.localPlace M B p ι e i).asIdeal ∧ z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2 ∧
    IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1) ∧
    jac P.u * Matrix.diagonal (s.rowUnit M B p ι e i 1) =
      L'.map (valRingCp p.val).subtype * cyclicTangent (s.rowSize M B p ι e i)
        (s.rowUnit M B p ι e i ζ) (s.integerAction M B p ι e z) ζ
        (W.map (valRingCp p.val).subtype * jac P.u)

/-- The original frame and section expansion, with smooth actions
of the members of an integral basis. Only at fixed primes is a
cotangent span required. -/
def IntegerData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (P : Parameters I T p.val)
      (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ∣ a.Q ∨ p.val ≤ Y x → SmoothAddition P ∧ s.BasisActions M B p ι e P) ∧
    (p.val ∣ a.Q → s.SmoothSimilitudes M B p ι e P U ∧ s.RamifiedSpans M B p ι e P)

omit [IsGalois ℚ K] in
theorem endomorphismData_of_integers (h : s.IntegerData M B p ι e L) :
    s.EndomorphismData M B p ι e L := by
  obtain ⟨T,hT,hD,P,U,hU,hF,hg,hf⟩ := h
  refine ⟨T,hT,hD,P,U,hU,hF,?_,?_⟩
  · intro hp
    obtain ⟨hS,hw⟩ := hf hp
    obtain ⟨ha,hb⟩ := hg (.inl hp)
    have hi := s.integerActions_of_basis M B p ι e P ha hb
    refine ⟨hS,ha,fun i => ?_⟩
    obtain ⟨z,ζ,W,L',hz,hz',hζ,hL⟩ := hw i
    exact ⟨z,ζ,W,hz,hz',hi.tangent,hζ,s.rowUnit_smooth M B p ι e P hi i hζ,hi.action z,L',hL⟩
  intro _ hy
  obtain ⟨ha,hb⟩ := hg (.inr hy)
  have hi := s.integerActions_of_basis M B p ι e P ha hb
  exact ⟨ha,s.residueActions_of_integers M B p ι e P hi⟩

variable (l : s.Levels) (D₀ : Budget a) {z : PadicAlgCl p.val}

def IntegerLocalExpansion (z : PadicAlgCl p.val) : Prop :=
  ∃ (d : Local.Chain (s.stageWindow l D₀) p z) (e : d.I ≃ InfinitePlace s.L),
    (∀ r, s.LocalShape p e (d.L r)) ∧ (∀ r, s.IntegerData M B p ι e (d.L r))

theorem endomorphismLocalExpansion_of_integers
    (h : s.IntegerLocalExpansion M B p ι l D₀ z) :
    s.EndomorphismLocalExpansion M B p ι l D₀ z := by
  obtain ⟨d,e,hq,hg⟩ := h
  exact ⟨d,e,hq,fun r => s.endomorphismData_of_integers M B p ι e _ (hg r)⟩

open scoped Matrix

variable [IsGalois ℚ B.L] {J R : Type} [Fintype J] [Fintype R] {r : ℕ}
    (T₀ : Matrix R J ℤ) (V : Matrix J (Fin r) B.L) (σ₀ : B.L →+* ℂ)

def IntegerRepresentatives : Prop :=
  ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L,
      (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T₀ * U = tensorGram B.L T₀ ∧
      ∀ ρ : B.L →+* PadicAlgCl p.val, ρ = ι ∨ ρ = ι.comp (conjugateAt σ₀) →
        ∀ i j, s.IntegerLocalExpansion M B p ρ l D₀ (ρ ((U * V) i j))

theorem cartierRepresentatives_of_integers
    (h : s.IntegerRepresentatives M B l D₀ T₀ V σ₀) :
    s.CartierRepresentatives M B l D₀ T₀ V σ₀ := by
  apply s.cartierRepresentatives_of_endomorphisms M B l D₀ T₀ V σ₀
  intro p hp ι
  obtain ⟨U,hU,hu⟩ := h p hp ι
  exact ⟨U,hU,fun ρ hρ i j =>
    s.endomorphismLocalExpansion_of_integers M B p ρ l D₀ (hu ρ hρ i j)⟩
end Colmez.ChosenBottom.Stage
