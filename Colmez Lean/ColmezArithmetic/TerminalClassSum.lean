import ColmezArithmetic.TerminalGlue
import ColmezArithmetic.TerminalFamily

/-!
# Apply terminal gluing before restriction of the vector of values

The input is the class sum of the direct lifts evaluated at the
translated source. No scalar or identity for glued lifts occurs in it.
-/

noncomputable section
open New New.IsSplitLevel Matrix Finset
open scoped Classical
namespace Colmez.Terminal

structure ClassSum (N : ℕ) [Fact N.Prime] (t f b : ℕ) {J : Type} (v : J → PadicAlgCl N) where
  X : Type
  terms : ℕ
  width : Fin (2 * t) → ℕ
  width_le : ∀ j, width j ≤ b
  ψ : AddChar (Fin f → ZMod N) (PadicAlgCl N)
  nontrivial : ∀ p, ∃ x, ψ (Pi.single p x) ≠ 1
  integral : Fin (2 * t) → Set X
  column : ∀ j, X → Fin (width j) → Fin f → ZMod N
  last : ∀ j, Fin (width j) → Fin f → ZMod N
  lift : Fin terms → Fin (2 * t) → (X → PadicAlgCl N) →ₗ[PadicAlgCl N] PadicAlgCl N
  vacuum : ∀ i j y, ‖lift i j (columnMode ψ (integral j) (column j) y)‖ ≤ 1
  coeff : Fin terms → J → PadicAlgCl N
  coeff_le : ∀ i k, ‖coeff i k‖ ≤ 1
  identity : v =
    ∑ i, (∏ j, lift i j (columnDatum (PadicAlgCl N) (integral j) (column j) (last j))) • coeff i

variable {E : Type} [Field E] {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
variable [CMType E] [WeilData E] [Λ : IsSplitLevel P N]
    {X : ℕ → Type} [∀ j : ℕ, Fintype (X j)] [∀ j : ℕ, DecidableEq (X j)]
    (π : ∀ j : ℕ, Rep ℂ (GL (X j ⊕ Unit) (LocProd P)))
    {L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1)}
    {γ : ℕ → ℂ}

variable {J : Type} {t f b : ℕ} (ρ : ℂ →+* PadicAlgCl N)
    (ev : π (2 * t) →ₗ[ℂ] (J → ℂ)) {φ : π 0} (d : ℕ → ℂ)

def family_of_direct (law : ∀ j, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    (hφ : φ ∈ ramified (π 0)) (hf : P.card = f)
    (hd : ∀ j < t, ‖ρ (d j)‖ ≤ (N : ℝ) ^ (2 * f * b))
    (hγ : ∀ i < 2 * t, ‖ρ (γ i)‖ ≤ 1)
    (w : ClassSum N t f b (ρ ∘ ev (compUpTo (fun i : ℕ => L i directDatum)
      (2 * t) ((upOperator (π 0) ^ t) φ)))) :
    DirectFamily N t f b
      (ρ ∘ ev (compUpTo (M := fun i : ℕ => π (2 * i)) (gluedLift π L d) t φ)) where
  X := w.X
  terms := w.terms
  width := w.width
  width_le := w.width_le
  ψ := w.ψ
  nontrivial := w.nontrivial
  integral := w.integral
  column := w.column
  last := w.last
  lift := w.lift
  vacuum := w.vacuum
  coeff := w.coeff
  coeff_le := w.coeff_le
  pairScalar := ρ ∘ d
  pair_le := hd
  γ := ρ ∘ γ
  gamma_le := hγ
  middleRank := fun j => Fintype.card (X (2 * j + 1) ⊕ Unit)
  identity := by
    rw [glued_eq π law hφ d t, map_smul, ← w.identity, hf]
    ext i
    simp only [Function.comp_apply, Pi.smul_apply,smul_eq_mul,glueScalar,
      map_mul,map_prod,map_natCast]

end Colmez.Terminal
