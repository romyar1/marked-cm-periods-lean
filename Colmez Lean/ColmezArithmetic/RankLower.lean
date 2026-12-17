import ColmezArithmetic.RankExplicit
import ColmezArithmetic.RankCompactWeight
import Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic

/-!
# Proposition on injectivity of the lower chain

The characters of the chosen auxiliary modulus and the framed lower
row are retained. The lists, edge polynomials, finite indicators,
principal indices and compact realization are all specified. The
remaining numerical hypotheses are the size, parity and separation
conditions of the construction.
-/

noncomputable section

open New New.Space NumberField Fintype

namespace Colmez.RankChain

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {𝔪 : Modulus E} {M k o H : ℕ}

/-- The actual weighted row followed by the identification with
algebraic forms on the compact group. -/
def Triangle.theta (D : Triangle E B T) (z : Auxiliary 𝔪 M) (o H : ℕ)
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (hc : IsHCParam κ e (D.param 0 M)) (hs : (D.space 0 M).IsStd) :
    D.Forms 0 0 →ₗ[ℂ] AlgForm (Column B T M) κ e :=
  ((D.space 0 M).toAlgForm hc).toLinearMap.comp (weighted (D.up z o H) (Triangle.index B T 𝔪) 0 M)

/-- A specific choice of all intermediate frames when the initial
space is fixed. The more general theorem below also accommodates a
prescribed lower row. -/
def signedRow {u : B → ℕ} (T : Type) [Fintype T] [DecidableEq T]
    (S : Space E B (originSign u 0)) : LowerRow E T u
  | 0 => S
  | l+1 => signedSpace E (rowSign T u 0 (l+1))

theorem signedRow_standard {u : B → ℕ} {L : B → ℤ} (T : Type) [Fintype T] [DecidableEq T]
    (S : Space E B (originSign u 0)) (h : InitialList u L o H M) (hM : 0 < M) :
    (signedRow T S M).IsStd := by
  cases M with
  | zero => omega
  | succ l => exact isStd_signedSpace (terminal_sign T h)

/-- The exact paper list, with the short consecutive segment and the
alternating tail. -/
abbrev marked (Y : LowerRow E T (label (k := k) (M := M))) (o H : ℕ) :=
  fromRow Y (initial o H) o H

/-- Proposition `prop:chain`, including the final weighted lower
chain in the actual compact realization. -/
theorem lower_chain (z : Auxiliary 𝔪 M) (Y : LowerRow E T (label (k := k) (M := M)))
    (hstd : (Y M).IsStd) (hk : Even k) (hk' : 2 ≤ k) (hm : Even M)
    (ho : k ≤ 2 * o) (ht : card T = 5 * (k-1+M))
    (hg : 500 * (2 * (k-1+M + M * card T)) ^ 3 + card T < H) :
    let D := marked Y o H
    (∀ i l, i+l ≤ M → Set.InjOn (forward (D.up z o H) i l) (D.level 𝔪 i)) ∧
    ∃ (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
      (hc : IsHCParam κ e (D.param 0 M)) (hs : (D.space 0 M).IsStd),
      Set.InjOn (D.theta z o H hc hs) (D.level 𝔪 0) := by
  intro D
  have hB := start_odd hk hk' hm
  have hne : Nonempty (Start k M) := card_pos_iff.mp (by rw [start_card]; omega)
  rw [← start_card k M] at ht hg
  have hT : Odd (card T) := ht.symm ▸ (show Odd (5 * card (Start k M)) from
    (show Odd 5 by decide).mul hB)
  have hH : card (Start k M) + card T ≤ 2 * H := by omega
  have h := initial_list (M := M) hk ho (by omega : 0 < H)
  have hr : D.Matches o H M := fromRow_matches Y h hB hT hg
  refine ⟨fun i l hl ↦ D.injective z o H hr ht hH hl, ?_⟩
  have hgap (w : InfinitePlace E) :
      (toHCParam (rowSign T D.label 0 M) (D.param 0 M w)).HasGap 0 := by
    dsimp only [D, marked]
    rw [fromRow_param]
    exact h.hasGap hB hT (by omega) (by omega) fun _ _ hh ↦ hh
  obtain ⟨κ, e, hc⟩ := compact_weight hgap
  have hs : (D.space 0 M).IsStd := by
    dsimp only [D, marked]
    rw [fromRow_space]
    exact hstd
  exact ⟨κ, e, hc, hs, D.lower_injective z o H hr ht hH ((D.space 0 M).toAlgForm hc)⟩

end Colmez.RankChain
