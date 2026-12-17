import ColmezArithmetic.TerminalEmbedding
import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms

/-!
# The local general linear representation on global algebraic forms

Use any relabelling of the distinguished coordinate and any basis of
the level lattice. Both choices disappear on the central translations.
-/
noncomputable section
open New New.Space New.IsSplitLevel Matrix GeneralLinearGroup SemilocalField NumberField
open scoped Classical
namespace Colmez.Terminal

variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {P : Finset (FinPlace E)} {N : ℕ}
    [Fact N.Prime] [Λ : IsSplitLevel P N]
    (i : n ⊕ Unit ≃ R) (g : Gf E R)

def localPoint : GL (n ⊕ Unit) (LocProd P) →* Gf E R :=
  (MulAut.conj g).toMonoidHom.comp (Λ.terminalEmbed.comp (reindexGL i).toMonoidHom)

theorem scalar_reindex (x : (O (F := LocProd P))ˣ) :
    reindexGL i (inclGL (GeneralLinearGroup.scalar (n ⊕ Unit) x)) =
      inclGL (GeneralLinearGroup.scalar R x) := by
  ext a b : 2
  by_cases h : a = b <;> simp [reindexGL,h]

theorem scalar_localPoint {ν : unitary (𝔸f E)} (w : P)
    (hi : ν.val ∈ Ô E) (hs : ∀ v : FinPlace E, v ≠ w.val → star v ≠ w.val → ν.val v = 1) :
    ∃ x : (O (F := LocProd P))ˣ, (∀ v : P, v ≠ w → Λ.reduction x v = 1) ∧
      localPoint i g (inclGL (GeneralLinearGroup.scalar (n ⊕ Unit) x)) = scalarFin R ν := by
  obtain ⟨x,hx,he⟩ := terminal_scalar (n := R) w hi hs
  refine ⟨x,hx,?_⟩
  change g * Λ.terminalEmbed (reindexGL i _) * g⁻¹ = _
  rw [scalar_reindex,he,← (New.Seesaw.commute_scalarFin g).eq,mul_inv_cancel_right]

variable (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
abbrev formRep (P : Finset (FinPlace E)) [Λ' : IsSplitLevel P N] :
    Rep ℂ (GL (n ⊕ Unit) (LocProd P)) :=
  Rep.of (X := AlgForm R κ e) ((algFormRep κ e).comp (localPoint i g))

theorem ramified_of_differences {φ : AlgForm R κ e}
    (hφ : ∀ w : P, ∃ (ν : unitary (𝔸f E)) (ψ : AlgForm R κ e), ν.val ∈ Ô E ∧
      (∀ v : FinPlace E, v ≠ w.val → star v ≠ w.val → ν.val v = 1) ∧
      ψ - algFormRep κ e (scalarFin R ν) ψ = φ) :
    φ ∈ ramified (formRep i g κ e P) := by
  intro w
  obtain ⟨ν,ψ,hi,hs,he⟩ := hφ w
  obtain ⟨x,hx,hg⟩ := scalar_localPoint i g w hi hs
  refine ⟨x,hx,ψ,?_⟩
  change ψ - algFormRep κ e (localPoint i g (inclGL (GeneralLinearGroup.scalar (n ⊕ Unit) x))) ψ = φ
  rw [hg,he]

end Colmez.Terminal
