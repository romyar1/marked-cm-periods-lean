import ColmezArithmetic.RankTriangle
import Colmez.RankChain
import New.Determinant.Chain.SquareLaw

/-!
# The full row injection from the real block rules

With the two real insertion rules as input, we choose the initial
descent functions by opposite-space conjugacy and extend them using
`nextDatum`. We verify the level and exchange conditions for these
specific functions. This proves the row injection and the assertion
about principal indices and compact realization in Proposition 5.
-/

noncomputable section

open New New.Space New.Exchange NumberField Fintype Matrix

namespace Colmez.RankChain.Triangle

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (D : Triangle E B T) {𝔪 : Modulus E} {M : ℕ} (z : Auxiliary 𝔪 M) (o H : ℕ)

/-- Extend a chosen datum on the first step of every row. -/
def descentData (p : ℕ → Datum B T 𝔪 0) (i : ℕ) : (l : ℕ) → Datum B T 𝔪 l
  | 0 => p i
  | l + 1 => nextDatum (descentData p i l)

def descent (p : ℕ → Datum B T 𝔪 0) (i l : ℕ) : D.Forms i (l+1) →ₗ[ℂ] D.Forms (i+1) l :=
  D.down z o H i l (descentData p i l)

variable [Nonempty B] (h : D.Matches o H M) (ht : card T = 5 * card B)
    (hH : card B + card T ≤ 2 * H)

include h in
theorem down_level (i : ℕ) (hi : i < M) (p : Datum B T 𝔪 0) (x : D.Forms i 1) :
    D.down z o H i 0 p x ∈ D.level 𝔪 (i+1) := by
  have hoff (w) (hw : w ∉ 𝔪.places) : ((z.ψ ^ (i+1))⁻¹) w = 1 := by
    rw [Pi.inv_apply, z.off_pow _ _ hw, inv_one]
  apply mem_levelSpace_formRep_iff.mpr
  exact principal_transposed (D.space (i+1) 0) (D.space i 1) 𝔪 (a := minusChar z o H (i+1))
    (z.right_weight o H _ _) (z.right_weight o H _ _) hoff hoff p
    (D.edge_down z o H h i 0 hi) x

include h ht in
/-- At each first pair the Rallis formula and kernel conjugation
supply a descent whose composite is injective on principal forms. -/
theorem initial_descent (i : ℕ) (hi : i < M) :
    ∃ p : Datum B T 𝔪 0, Set.InjOn ((D.down z o H i 0 p).comp (D.up z o H i 0))
      (D.level 𝔪 i) := by
  have hr : 2 * card B < card (B ⊕ T) := by rw [card_sum]; have := card_pos (α := B); omega
  let a := plusChar z o H (i+1)
  have := z.left_weight o H (i+1) (card B)
  have := z.left_weight o H (i+1) (card (B ⊕ T))
  have hinj : Set.InjOn (D.up z o H i 0) (D.level 𝔪 i) :=
    first_lift_injective (D.origin i) 𝔪 (D.space i 1) a (z.off_pow (i+1)) z.nonempty
      (h.horiz i 0 hi) hr
  exact exists_injective_descent (D.origin i) (D.space i 1) D.initial a
    (D.edge_up z o H h i 0 hi) (D.edge_down z o H h i 0 hi)
    (pointDatum 𝔪.ResidueRing) hinj

include h ht hH in
/-- The four arithmetic arrows satisfy every required exchange.
No nonzero assumption is placed on the proportionality scalar. -/
theorem exchange (p : ℕ → Datum B T 𝔪 0) :
    Exchanges (D.up z o H) (D.descent z o H p) M := by
  apply exchanges_of_orders
  intro i l hi
  have hcard : card (Column B T (l+1)) = card (Column B T l) + card T := by
    rw [column_card, column_card, Nat.succ_mul, add_assoc]
  have hfew : 2 * negCount (rowSign T D.label i (l+1) ⊕ᵥ rowSign T D.label (i+1) (l+1)) + 2 ≤
      card (Column B T (l+1) ⊕ Column B T l ⊕ T) := by
    rw [negCount_sumElim, card_sum, card_sum, ← hcard, column_card, Nat.succ_mul l (card T)]
    have := card_pos (α := B)
    have := row_count_le T D.label i (l+1)
    have := row_count_le T D.label (i+1) (l+1)
    omega
  have hlarge : card (Column B T (l+1)) ≤ (l+1) * (2 * H) := by
    rw [column_card, Nat.succ_mul]
    have h₁ := Nat.mul_le_mul_left l (show card T ≤ 2 * H by omega)
    rw [Nat.succ_mul]
    omega
  have hu := D.edge_up z o H h i (l+1) (by omega)
  have hu' := D.edge_up z o H h (i+1) l (by omega)
  rw [show i+(l+1)+1 = (i+1)+(l+1) by omega] at hu
  rw [show i+1+l+1 = (i+1)+(l+1) by omega] at hu'
  obtain ⟨c, hc⟩ := arithmetic_exchange z o H (D.space (i+1) l) (D.space i (l+1))
    (D.space i (l+2)) (D.space (i+1) (l+1)) (i+1) (l+1) (by omega) (by omega)
    hcard (square_signs T D.label i l) hfew hlarge hu
    (D.edge_down z o H h i (l+1) (by omega)) hu' (D.edge_down z o H h i l (by omega))
  refine ⟨(card (GL (Column B T l) 𝔪.ResidueRing) : ℂ),
    c * card (GL (Column B T (l+2)) 𝔪.ResidueRing),
    Nat.cast_ne_zero.mpr card_ne_zero, fun x ↦ ?_⟩
  unfold up
  rw [show i+(l+1)+1 = (i+1)+(l+1) by omega, show i+1+l+1 = (i+1)+(l+1) by omega]
  exact hc (descentData p i l) x

include h ht hH in
/-- The row assertion of Proposition `prop:chain` for the actual theta
operators. It is simultaneous in the row and length. -/
theorem injective {i s : ℕ} (his : i + s ≤ M) :
    Set.InjOn (forward (D.up z o H) i s) (D.level 𝔪 i) := by
  have hchoose (j : ℕ) : ∃ p : Datum B T 𝔪 0, j < M →
      Set.InjOn ((D.down z o H j 0 p).comp (D.up z o H j 0)) (D.level 𝔪 j) := by
    by_cases hj : j < M
    · obtain ⟨p, hp⟩ := D.initial_descent z o H h ht j hj
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun hj' ↦ (hj hj').elim⟩
  choose p hp using hchoose
  exact forward_injective (D.up z o H) (D.descent z o H p) (D.level 𝔪)
    (D.exchange z o H h ht hH p)
    (fun j hj y _ ↦ D.down_level z o H h j hj (p j) (D.up z o H j 0 y)) hp his

/-- The principal reduction index at each column. -/
def index (B T : Type) [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (𝔪 : Modulus E) (l : ℕ) : ℂ := card (GL (Column B T l) 𝔪.ResidueRing)

include h ht hH in
/-- In particular the weighted lower chain followed by a compact
realization is injective on the initial principal space. -/
theorem lower_injective {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (e : D.Forms 0 M ≃ₗ[ℂ] Y) :
    Set.InjOn (e.toLinearMap.comp (weighted (D.up z o H) (index B T 𝔪) 0 M)) (D.level 𝔪 0) :=
  weighted_injective (D.up z o H) (index B T 𝔪) (fun _ _ ↦ Nat.cast_ne_zero.mpr card_ne_zero)
    (D.level 𝔪 0) (D.injective z o H h ht hH (by omega)) e

end Colmez.RankChain.Triangle
