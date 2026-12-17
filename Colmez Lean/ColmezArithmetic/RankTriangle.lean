import ColmezArithmetic.RankSigns
import ColmezArithmetic.RankExchange
import ColmezArithmetic.RankOpposite
import Lib.Weil.Lift
import Lib.Weil.Seesaw

/-!
# The marked-period triangle of theta lifts

The finite coordinates are nested by disjoint union. The first column
uses successive opposite spaces with the same parameters. A node
elsewhere uses the prescribed signature with any framed realization.
All arrows are the actual lifts attached to joint harmonics. The
real-place hypotheses below are the two block rules before negating
the parameters of the reverse edge.
-/

noncomputable section

open New New.Space New.Exchange New.Fock NumberField Fintype

namespace Colmez.RankChain

structure Triangle (E B T : Type) [Field E] [CMType E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T] where
  label : B → ℕ
  base : Space E B (originSign label 0)
  tail : ∀ i l, Space E (Column B T (l+1)) (rowSign T label i (l+1))
  initial : InfinitePlace E → B → ℤ
  extra : ∀ (_i l : ℕ), InfinitePlace E → Column B T (l+1) → ℤ

namespace Triangle

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (D : Triangle E B T)

def origin : (i : ℕ) → Space E B (originSign D.label i)
  | 0 => D.base
  | i + 1 => (origin i).neg

def space (i : ℕ) : (l : ℕ) → Space E (Column B T l) (rowSign T D.label i l)
  | 0 => D.origin i
  | l + 1 => D.tail i l

def param (i : ℕ) : (l : ℕ) → InfinitePlace E → Column B T l → ℤ
  | 0 => D.initial
  | l + 1 => D.extra i l

abbrev kernels (i l : ℕ) := kernelPair (D.param i l) (rowSign T D.label i l)

abbrev Forms (i l : ℕ) := (D.space i l).Form (D.kernels i l false)

variable {𝔪 : Modulus E} {M : ℕ} (z : Auxiliary 𝔪 M) (o H : ℕ)

abbrev level (𝔪 : Modulus E) (i : ℕ) := principalForms (D.space i 0) 𝔪 (D.kernels i 0 false)

abbrev γ (j l : ℕ) (_ : InfinitePlace E) : ℤ :=
  (↑(card (Column B T l) / 2) : ℤ) - ↑(o + (2 * j + 1) * H)

abbrev δ (j l : ℕ) (w : InfinitePlace E) : ℤ :=
  (card (Column B T l) : ℤ) - γ (B := B) (T := T) o H j l w

abbrev pos := γ (B := B) (T := T) (E := E) o H
abbrev neg := δ (B := B) (T := T) (E := E) o H

/-- The two insertion rules at infinity, without any lift hypotheses. -/
structure Matches (M : ℕ) : Prop where
  horiz : ∀ i l, i + l < M →
    ParamsCorrespond (pos (B := B) (T := T) o H (i+l+1) l)
      (pos (B := B) (T := T) o H (i+l+1) (l+1))
      (D.param i l) (D.param i (l+1)) (rowSign T D.label i l) (rowSign T D.label i (l+1))
  diag : ∀ i l, i + l < M →
    ParamsCorrespond (pos (B := B) (T := T) o H (i+1) l)
      (pos (B := B) (T := T) o H (i+1) (l+1))
      (D.param (i+1) l) (D.param i (l+1)) (-rowSign T D.label (i+1) l)
      (rowSign T D.label i (l+1))

def polyUp (i l : ℕ) :=
  jointHarmonic (pos (B := B) (T := T) o H (i+l+1) l)
    (pos (B := B) (T := T) o H (i+l+1) (l+1))
    (D.param i l) (D.param i (l+1)) (rowSign T D.label i l) (rowSign T D.label i (l+1))

def polyDown (i l : ℕ) :=
  jointHarmonic (neg (B := B) (T := T) o H (i+1) l)
    (neg (B := B) (T := T) o H (i+1) (l+1))
    (-D.param (i+1) l) (-D.param i (l+1)) (rowSign T D.label (i+1) l) (rowSign T D.label i (l+1))

/-- The indicator of the standard inclusion at every forward step. -/
def up (i l : ℕ) : D.Forms i l →ₗ[ℂ] D.Forms i (l+1) :=
  modLift (D.space i l) (D.space i (l+1)) (plusChar z o H (i+l+1))
    (D.polyUp o H i l) (pointDatum 𝔪.ResidueRing) (D.kernels i l false) (D.kernels i (l+1) false)

abbrev Datum (B T : Type) [Fintype B] [Fintype T] (𝔪 : Modulus E) (l : ℕ) :=
  Matrix (Column B T (l+1)) (Column B T l) 𝔪.ResidueRing → ℂ

/-- A reverse step for an arbitrary residue function. -/
def down (i l : ℕ) (p : Datum B T 𝔪 l) : D.Forms i (l+1) →ₗ[ℂ] D.Forms (i+1) l :=
  modTransposedLift (D.space (i+1) l) (D.space i (l+1)) (minusChar z o H (i+1))
    (D.polyDown o H i l) p (D.kernels i (l+1) false) (D.kernels (i+1) l false)

variable [Nonempty B] (h : D.Matches o H M)
include h

theorem edge_up (i l : ℕ) (hi : i + l < M) :
    IsEdgeFamily (fun _ : Unit ↦ plusChar z o H (i+l+1))
      (D.kernels i l) (D.kernels i (l+1)) false (D.polyUp o H i l) :=
  isEdgeFamily_of_paramsCorrespond _ false (ψ := fun _ ↦ z.ψ ^ (i+l+1))
    (fun _ ↦ z.left_weight o H _ _) (fun _ ↦ z.left_weight o H _ _) (h.horiz i l hi)

theorem edge_down (i l : ℕ) (hi : i + l < M) :
    IsEdgeFamily (fun _ : Unit ↦ minusChar z o H (i+1))
      (D.kernels (i+1) l) (D.kernels i (l+1)) true (D.polyDown o H i l) := by
  have hc := (h.diag i l hi).neg
  rw [neg_neg] at hc
  exact isEdgeFamily_of_paramsCorrespond _ true (ψ := fun _ ↦ (z.ψ ^ (i+1))⁻¹)
    (fun _ ↦ z.right_weight o H _ _) (fun _ ↦ z.right_weight o H _ _) hc

end Triangle
end Colmez.RankChain
