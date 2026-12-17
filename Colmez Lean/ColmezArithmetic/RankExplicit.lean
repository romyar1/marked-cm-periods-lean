import ColmezArithmetic.RankTriangleChain
import ColmezArithmetic.RankBlockRule
import ColmezArithmetic.RankInitial
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.ClassField.HeckeCharacter.TameModulus

/-!
# The lower triangle with the explicit parameter lists

Keep the given framed lower row in its entirety, use the opposite
frames at length zero and use signed diagonal spaces everywhere else.
The real insertion rules and the principal index are proved here.
-/

noncomputable section

open New New.Space NumberField Fintype Matrix

namespace Colmez.RankChain

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    {u : B → ℕ} {L : B → ℤ} {o H M : ℕ}

/-- The given lower row, with its own choices of finite frames. -/
abbrev LowerRow (E T : Type) [Field E] [CMType E] [Fintype T] [DecidableEq T]
    (u : B → ℕ) := ∀ l, Space E (Column B T l) (rowSign T u 0 l)

/-- Complete the first row by diagonal spaces above it. -/
def fromRow (Y : LowerRow E T u) (L : B → ℤ) (o H : ℕ) : Triangle E B T where
  label := u
  base := Y 0
  tail
    | 0, l => Y (l+1)
    | i+1, l => signedSpace E (rowSign T u (i+1) (l+1))
  initial := fun _ ↦ L
  extra := fun i l _ ↦ listAt L o H i (l+1)

theorem fromRow_param (Y : LowerRow E T u) (L : B → ℤ) (o H i l : ℕ) :
    (fromRow Y L o H).param i l = fun _ ↦ listAt L o H i l := by
  cases l with
  | zero =>
    funext w x
    change L x = L x - ↑(0 % 2 : ℕ)
    simp
  | succ l => rfl

theorem fromRow_space (Y : LowerRow E T u) (L : B → ℤ) (o H l : ℕ) :
    (fromRow Y L o H).space 0 l = Y l := by cases l <;> rfl

/-- Both edges are genuine parameter correspondences. -/
theorem fromRow_matches (Y : LowerRow E T u) (h : InitialList u L o H M)
    (hB : Odd (card B)) (hT : Odd (card T))
    (hg : 500 * (2 * (card B + M * card T)) ^ 3 + card T < H) :
    (fromRow Y L o H).Matches o H M := by
  constructor
  · intro i l hl
    rw [fromRow_param, fromRow_param]
    have hf : Insertion u i i l (i+l+1) (rowSign T u i l) := .inl ⟨rfl, rfl, rfl⟩
    exact fun _ ↦ hf.block_rule h hB hT hl (gap_all B T hg (by omega))
  · intro i l hl
    rw [fromRow_param, fromRow_param]
    have hr : Insertion u (i+1) i l (i+1) (-rowSign T u (i+1) l) := .inr ⟨rfl, rfl, rfl⟩
    exact fun _ ↦ hr.block_rule h hB hT hl (gap_all B T hg (by omega))

omit [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] in
theorem terminal_sign (T : Type) (h : InitialList u L o H M) : rowSign T u 0 M = 1 := by
  funext x
  rw [row_coord]
  cases coord 0 M x with
  | inl b =>
    change entrySign 0 M (u b) = 1
    unfold entrySign
    rw [zero_add, Nat.sub_zero, min_eq_right (h.label b)]
    exact (show Even (u b + u b) from ⟨u b, rfl⟩).neg_one_pow
  | inr p => rfl

omit [WeilData E] in
/-- The normalization in the chain is exactly the index of principal
level in the standard integral subgroup. -/
theorem principal_index (B T : Type) [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (𝔪 : Modulus E) (l : ℕ) :
    Triangle.index B T 𝔪 l = (stdLevelIndex (𝔪.levelOfSubgroup
      (⊥ : Subgroup (GL (Column B T l) 𝔪.ResidueRing))) : ℂ) := by
  rw [Modulus.stdLevelIndex_levelOfSubgroup, Subgroup.index_bot, Nat.card_eq_fintype_card]
  rfl

end Colmez.RankChain
