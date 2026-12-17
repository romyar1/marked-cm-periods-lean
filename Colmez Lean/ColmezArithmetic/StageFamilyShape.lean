import ColmezArithmetic.StageFamilyCount
import ColmezArithmetic.LocalShape
import ColmezArithmetic.SeparationSize

/-!
# The local column table at every arithmetic edge

The Schur shape is the input diagram of the upper chain. Its two exceptional
heights give exactly the long-column and initial rectangular terms. The
remaining heights contribute at most the polynomial allowance, uniformly in
the target rank and in the finite place.
-/
noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical

namespace Colmez.Scales

theorem height_remainder {x W : ℕ} (hx : 8 ≤ x) (hw : W ≤ rankMax x) :
    m x * (W * (4 * R x ^ 8)) ≤ x ^ 60 := by
  calc
    _ ≤ x * (x ^ 8 * (x * x ^ 48)) := Nat.mul_le_mul (m_le_x (by omega))
      (Nat.mul_le_mul (hw.trans (rank_bound hx)) (Nat.mul_le_mul (by omega) (height_upper hx)))
    _ = x ^ 58 := by rw [← pow_succ' x 48, ← pow_add, ← pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem o_real (Q x : ℕ) : (o Q x : ℝ) = (a Q x : ℝ) / Y x := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Y_pos x).ne')).mpr
  exact_mod_cast o_mul_Y Q x

end Colmez.Scales
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x)

theorem diagram_k : (s.diagram hx).k = k x := (half_ranks hx).1

theorem family_count (i : InfinitePlace s.L) (N : ℕ) (hN : N ≤ rankMax x) :
    Local.count (s.diagram hx).input N i ≤
      (if i ∈ s.long then Scales.a a.Q x else 0) + k x * o a.Q x + x ^ 60 := by
  have h := (s.diagram hx).weighted_input i N N id (fun _ hj ↦ hj.le)
  simp only [id_eq, one_mul, s.diagram_k hx, (s.grid hx).1] at h
  exact h.trans (Nat.add_le_add_left (height_remainder hx hN) _)

theorem family_short (i : InfinitePlace s.L) (hi : i ∉ s.long) (N : ℕ) :
    (Local.columns (s.diagram hx).input N i : ℝ) ≤
      (Scales.a a.Q x : ℝ) / (Y x : ℝ) + (x : ℝ) ^ 60 := by
  have hm : 1 ≤ rankMax x := by
    have := (k_bounds (x := x) (by omega)).1
    unfold rankMax
    omega
  have hz : (s.diagram hx).singles i = 0 := ite_eq_right hi
  have h := (s.diagram hx).weighted_input i N 1 (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
  rw [hz, one_mul, one_mul, zero_add, (s.grid hx).1] at h
  rw [Local.columns,Fin.sum_univ_eq_sum_range ((s.diagram hx).input i), ← o_real]
  have he : (∑ j ∈ range N, (s.diagram hx).input i j) ≤ o a.Q x + x ^ 60 := by
    simp only [one_mul] at h
    have hh := height_remainder hx hm
    rw [one_mul] at hh
    exact h.trans (Nat.add_le_add_left hh _)
  exact_mod_cast he

theorem family_shape (p : Nat.Primes) (r : ℕ) (hr : r < m x)
    (L : Local.Family (InfinitePlace s.L) p.val) (hκ : L.κ = (s.diagram hx).input)
    (hm : Fintype.card L.m = Fintype.card (Rows x (r+1))) :
    s.LocalShape p (Equiv.refl _) L := by
  have hk := (k_bounds (x := x) (by omega)).1
  have hrank : Fintype.card L.m ≤ rankMax x := by
    rw [hm,Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
  refine ⟨?_,hrank,?_,?_,?_⟩
  · rw [hm,Fintype.card_fin]
    omega
  · intro i hi
    rw [s.mem_sources] at hi
    rw [hκ, (s.diagram hx).source_row i 1 (by rw [s.diagram_k hx]; omega), ite_eq_left rfl]
    exact ite_eq_left hi
  · intro i hi
    rw [s.mem_sources] at hi
    rw [Local.Family.cost,hκ]
    exact s.family_short hx i hi _
  · intro i
    simp only [hκ,s.mem_sources,Equiv.refl_apply]
    exact s.family_count hx i _ hrank

variable (p : Nat.Primes) (r : ℕ) (hr : r < m x) (J : Type) [Fintype J]
    (F : J → MvPowerSeries (InfinitePlace s.L × Rows x (r+1) × Rows x r) ℂ_[p.val])

/-- The actual rows on both sides of the Schur jet, with the source diagram. -/
def edgeFamily : Local.Family (InfinitePlace s.L) p.val where
  n := Rows x r
  m := Rows x (r+1)
  J := J
  κ := (s.diagram hx).input
  fits := ((s.diagram hx).lift_weight (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
    (s.row_rank hx r) (s.row_rank hx (r+1))).1
  F := F

theorem edgeFamily_shape : s.LocalShape p (Equiv.refl _) (s.edgeFamily hx p r hr J F) :=
  s.family_shape hx p r hr _ rfl rfl

end Colmez.ChosenBottom.Stage
