import ColmezArithmetic.TerminalFamily

/-!
# The adapted final block at a marked stage

Use the actual labels of the chosen CM type and the Gaussian
generator in the restriction map. The direct family is supplied
before restriction, in the adapted gauge.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (B : CMModel (ω.comp M.ι) (s.field.induce S))

abbrev CpN := PadicAlgCl (s.terminal l).val

def atLabel (ρ : B.L →+* s.CpN l) (i : InfinitePlace s.L) : s.L →+* s.CpN l :=
  ρ.comp (B.φ.comp (s.label M i)).toRingHom

def terminalFactor (ρ : B.L →+* s.CpN l) (i : InfinitePlace s.L) :=
  s.atLabel l M B ρ i (s.branch hx l hc).restrictionFactor

def adaptedLast (ρ : B.L →+* s.CpN l) (i : InfinitePlace s.L) :=
  Terminal.lastUnit (s.atLabel l M B ρ i) (s.branch hx l hc).restrictionFactor

theorem adaptedLast_norm (ρ : B.L →+* s.CpN l) (i : InfinitePlace s.L) :
    ‖(s.adaptedLast hx l hc M B ρ i : s.CpN l)‖ = ‖s.terminalFactor hx l hc M B ρ i‖⁻¹ :=
  Terminal.lastUnit_norm (p := (s.terminal l).val) l.terminal.stageSplit (s.atLabel l M B ρ i)
    (s.branch hx l hc).restriction_norm

end Colmez.ChosenBottom.Stage

namespace Colmez.Arch.Restriction
variable {I n n' : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {N : ℕ} [Fact N.Prime]
    (d : Restriction I) (ι : n ⊕ Unit ≃ n')
    (B : Matrix (WeylIndex n d.output) (WeylIndex n' d.input) ℤ)
    (s : I → (PadicAlgCl N)ˣ) (z : I → PadicAlgCl N) (t f b : ℕ)

/-- The input vector v is the value before applying either gauge.
The block identity describes the inverse in the adapted bases. -/
def BlockEntry (a : PadicAlgCl N) : Prop :=
  ∃ (g : I → GL n (PadicAlgCl N)) (X : I → GL n' (PadicAlgCl N))
    (v : WeylIndex n' d.input → PadicAlgCl N) (i : WeylIndex n d.output),
    (∀ i, (X i).val = New.GL.blockScalar (fun _ : I => ι) (fun j => (g j).val)
      (fun j => (s j).val) i) ∧
    Nonempty (Terminal.DirectFamily N t f b (weylRep d.input d.twist X *ᵥ v)) ∧
    a = (weylRep d.output d.twist g *ᵥ
      ((∏ k, z k ^ ((d.m : ℤ) * d.H - d.singles k)) •
        (B.map (Int.cast : ℤ → PadicAlgCl N) *ᵥ v))) i

theorem block_direct (he : d.Equivariant ι B) (hs : ∀ i, ‖(s i : PadicAlgCl N)‖ = ‖z i‖⁻¹)
    {a : PadicAlgCl N} (w : d.BlockEntry ι B s z t f b a) :
    Nonempty (DirectExpansion N t f b a) := by
  obtain ⟨g, X, v, i, hx, ⟨h⟩, rfl⟩ := w
  exact restriction_direct he g s X hx z hs v h i

end Colmez.Arch.Restriction

namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (B : CMModel (ω.comp M.ι) (s.field.induce S))


local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def AdaptedEntry (z : s.CpN l) : Prop :=
  ∃ ρ : B.L →+* s.CpN l,
    (s.diagram hx).BlockEntry (s.lastRow hx) (s.branch hx l hc).B
      (s.adaptedLast hx l hc M B ρ) (s.terminalFactor hx l hc M B ρ) (m x / 2) s.f (b a.Q x) z

theorem adapted_direct {z : s.CpN l} (w : s.AdaptedEntry hx l hc M B z) :
    Nonempty (DirectExpansion (s.terminal l).val (m x / 2) s.f (b a.Q x) z) := by
  obtain ⟨ρ, e⟩ := w
  exact (s.diagram hx).block_direct _ _ _ _ _ _ _ (s.covariance hx l hc)
    (s.adaptedLast_norm hx l hc M B ρ) e

end Colmez.ChosenBottom.Stage
