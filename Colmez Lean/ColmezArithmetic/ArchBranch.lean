import Lib.GLn.Branching.IntegralMap

/-!
# Final restriction in §§4 and 7

At each height in the rank sequence we keep H − (t+1)/2 columns.
All singletons and the remaining columns lose one box. Thus the large
family at k is charged at height k−1, outside the norm cutoff.
We write K and V for k/2 and (t+1)/2, respectively.
-/

noncomputable section

namespace Colmez.Arch

open New Matrix Finset Fintype Real

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The set of source ranks may be any increasing set with the stated
minimum. The arithmetic progression used in the paper is included. -/
structure Restriction (I : Type) where
  K : ℕ
  V : ℕ
  H : ℕ
  o : ℕ
  a : ℕ
  marks : Finset I
  heights : Finset ℕ
  hK : 0 < K
  hV : V ≤ H
  hfirst : K ≤ o + 2 * H
  start : 2 * K ∈ heights
  lower : ∀ j ∈ heights, 2 * K ≤ j

namespace Restriction

variable (d : Restriction I)

def k := 2 * d.K
def b := d.H - d.V
def m := d.heights.card
def first := d.o + 2 * d.H - d.K

def singles (i : I) : ℕ := if i ∈ d.marks then d.a else 0

def keep (_ : I) (j : ℕ) := if j ∈ d.heights then d.b else 0

def shorten (i : I) (j : ℕ) :=
  (if j = 1 then d.singles i else 0) + (if j = d.k then d.first else 0) +
    (if j ∈ d.heights.erase d.k then d.b else 0)

def input : I → ℕ → ℕ := d.shorten + d.keep

def output (i : I) (j : ℕ) := d.keep i j + d.shorten i (j + 1)

/-- The determinant exponent n_{m−1}/2 − w_m. -/
def twist (_ : I) : ℤ :=
  d.K + ((d.m : ℤ) - 1) * d.V - (d.o + (2 * (d.m : ℤ) + 1) * d.H)

omit [Fintype I] [DecidableEq I] in
theorem keep_small (i : I) (j : ℕ) (hj : j < d.k) : d.keep i j = 0 :=
  ite_eq_right fun h => hj.not_ge (d.lower j h)

omit [Fintype I] in
theorem output_le (i : I) (j : ℕ) (hj : d.k ≤ j) : d.output i j ≤ 2 * d.H := by
  have hk : 2 ≤ d.k := Nat.mul_le_mul_left 2 d.hK
  unfold output keep shorten b
  rw [ite_eq_right (show j + 1 ≠ 1 by omega), ite_eq_right (show j + 1 ≠ d.k by omega)]
  split_ifs <;> omega

/-- The number of boxes in the part actually charged by the integral
branching theorem. -/
theorem boxes_le (r : ℕ) :
    (∑ i : I, ∑ j ∈ Ico d.k r, j * d.output i j) ≤ Fintype.card I * r ^ 2 * (2 * d.H) := by
  calc
    _ ≤ ∑ _i : I, ∑ _j ∈ Ico d.k r, r * (2 * d.H) :=
      sum_le_sum fun i _ => sum_le_sum fun j hj => Nat.mul_le_mul
        (mem_Ico.mp hj).2.le (d.output_le i j (mem_Ico.mp hj).1)
    _ = Fintype.card I * ((r - d.k) * (r * (2 * d.H))) := by simp
    _ ≤ Fintype.card I * (r * (r * (2 * d.H))) := by gcongr; exact Nat.sub_le _ _
    _ = _ := by ring

/-- Summing the shortened columns and adding the determinant twist
leaves precisely the long row minus m H. -/
theorem exponent {r : ℕ} (hr : ∀ j ∈ d.heights, j < r) (i : I) :
    (diagramWeight (fun _ : I => r) d.shorten (i, 0) : ℤ) + d.twist i =
      (d.singles i : ℤ) - d.m * d.H := by
  have hk : 2 ≤ d.k := Nat.mul_le_mul_left 2 d.hK
  have h1 : 1 ∈ Ioo 0 r := mem_Ioo.mpr ⟨by decide, lt_of_lt_of_le (by decide : 1 < 2)
    (hk.trans (hr d.k d.start).le)⟩
  have h2 : d.k ∈ Ioo 0 r := mem_Ioo.mpr ⟨by omega, hr d.k d.start⟩
  have hsub : d.heights.erase d.k ⊆ Ioo 0 r := by
    intro j hj
    have ht := (mem_erase.mp hj).2
    exact mem_Ioo.mpr ⟨lt_of_lt_of_le (by omega : 0 < d.k) (d.lower j ht), hr j ht⟩
  have hm : 0 < d.m := card_pos.mpr ⟨d.k, d.start⟩
  rw [diagramWeight_apply]
  change (↑(∑ j ∈ Ioo 0 r, d.shorten i j) : ℤ) + _ = _
  simp only [shorten, sum_add_distrib, Finset.sum_ite_eq', ite_eq_left h1, ite_eq_left h2,
    Finset.sum_ite_mem, inter_eq_right.mpr hsub, sum_const, card_erase_of_mem (show d.k ∈ d.heights from d.start), smul_eq_mul]
  unfold twist first b m
  unfold m at hm
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub d.hfirst, Nat.cast_sub d.hV,
    Nat.cast_sub hm]
  push_cast
  ring

/-- At each mark z is the complex value of the conjugate of the level
generator. This is the scalar used on restriction. -/
def scalar (z : I → ℂ) : ℂ := ∏ i, z i ^ ((d.m : ℤ) * d.H - d.singles i)

theorem scalar_norm (σ : ℂ →+* ℂ) {z : I → ℂ} {N : ℝ} (hN : 0 < N)
    (hz : ∀ i, ‖σ (z i)‖ ^ 2 = N) :
    ‖σ (d.scalar z)‖ ^ 2 =
      exp (Fintype.card I * d.m * d.H * log N - d.marks.card * d.a * log N) := by
  let e (i : I) := (d.m : ℤ) * d.H - d.singles i
  have hterm (i : I) : ‖σ (z i ^ e i)‖ ^ 2 = exp ((e i : ℝ) * log N) := by
    rw [map_zpow₀, norm_zpow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (e i), _root_.zpow_mul,
      zpow_natCast, hz, ← log_zpow, exp_log (zpow_pos hN _)]
  have hs : (∑ i, (d.singles i : ℝ)) = d.marks.card * (d.a : ℝ) := by
    simp [singles, apply_ite Nat.cast, Finset.sum_ite_mem]
  rw [scalar, map_prod, norm_prod, ← Finset.prod_pow]
  change (∏ i, ‖σ (z i ^ e i)‖ ^ 2) = _
  simp_rw [hterm]
  rw [← Real.exp_sum, ← Finset.sum_mul]
  simp only [e, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Finset.sum_sub_distrib, hs,
    sum_const, card_univ, nsmul_eq_mul]
  ring_nf

def boxes (r : ℕ) := Fintype.card I * r ^ 2 * (2 * d.H)

def cost (r : ℕ) (N : ℝ) :=
  6 * (d.boxes r : ℝ) * log (d.boxes r) + Fintype.card I * d.m * d.H * log N

private theorem exp_boxes (L : ℕ) :
    (((L : ℝ) ^ L) ^ 3) ^ 2 = exp (6 * L * log L) := by
  by_cases h : L = 0
  · simp [h]
  rw [show (6 : ℝ) * L * log L = (2 : ℕ) * ((3 : ℕ) * (L * log (L : ℝ))) by
    push_cast; ring, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- The full block covariance, including the last diagonal unit.
The displayed exponent is the negative of the scalar used on restriction. -/
def Equivariant (ι : n ⊕ Unit ≃ n')
    (B : Matrix (WeylIndex n d.output) (WeylIndex n' d.input) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (g : I → GL n R) (s : I → Rˣ) (x : I → GL n' R),
    (∀ i, (x i).val = New.GL.blockScalar (fun _ : I => ι) (fun i => (g i).val)
      (fun i => (s i).val) i) →
    B.map (Int.cast : ℤ → R) * weylRep d.input d.twist x =
      (∏ i, s i ^ ((d.singles i : ℤ) - d.m * d.H)) •
        (weylRep d.output d.twist g * B.map (Int.cast : ℤ → R))

/-- The integral matrix is selected before the embedding. An arbitrary
complex automorphism preserves its entries, so only the scalar and the
input vector have to be transported. -/
theorem exists_equivariant_map (ι : n ⊕ Unit ≃ n') (hr : ∀ j ∈ d.heights, j < Fintype.card n) :
    ∃ B : Matrix (WeylIndex n d.output) (WeylIndex n' d.input) ℤ,
      d.Equivariant ι B ∧
      SpansBranchingMaps (fun _ : I => ι) d.twist d.twist (B.map (Int.cast : ℤ → ℂ)) ∧
      ∀ (σ : ℂ →+* ℂ) (z : I → ℂ) (N : ℝ), 0 < N → (∀ i, ‖σ (z i)‖ ^ 2 = N) →
      ∀ ξ : WeylIndex n' d.input → ℂ,
        √(weylNormSq (σ ∘ (d.scalar z • ((B.map (Int.cast : ℤ → ℂ)) *ᵥ ξ)))) ≤
          exp ((d.cost (Fintype.card n) N - d.marks.card * d.a * log N) / 2) *
            √(weylNormSq (σ ∘ ξ)) := by
  have ht (i : I) : d.twist i = d.twist i + d.keep i (Fintype.card n) := by
    have h : Fintype.card n ∉ d.heights := fun h => lt_irrefl _ (hr _ h)
    simp [keep, h]
  obtain ⟨B, hcov, hB, hs⟩ := exists_branching_matrix (fun _ : I => ι) d.output d.k d.twist d.twist
    (κ := d.input) (γ := d.shorten) (κ' := d.keep) rfl (fun _ _ _ => rfl) d.keep_small ht
  refine ⟨B, ?_, hs, ?_⟩
  · intro R _ g s x h
    have hh := hcov R g s x h
    have he (i : I) :
        (diagramWeight (rankAt fun _ : I => n') d.shorten (i, 0) : ℤ) + d.twist i =
          (d.singles i : ℤ) - d.m * d.H :=
      d.exponent (fun j hj => (hr j hj).trans (by
        have h' := Fintype.card_congr ι
        rw [Fintype.card_sum, Fintype.card_unit] at h'
        exact (Nat.lt_succ_self (Fintype.card n)).trans_eq h')) i
    simp_rw [he] at hh
    exact hh
  intro σ z N hN hz ξ
  have hmap : σ ∘ (B.map (Int.cast : ℤ → ℂ) *ᵥ ξ) =
      B.map (Int.cast : ℤ → ℂ) *ᵥ (σ ∘ ξ) := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [weylNormSq_comp_smul, d.scalar_norm σ hN hz, hmap]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (weylNormSq_nonneg _), ← Real.exp_nat_mul]
  apply (mul_le_mul_of_nonneg_left
    (hB (d.boxes (Fintype.card n)) (d.boxes_le _) (σ ∘ ξ)) (exp_pos _).le).trans_eq
  rw [exp_boxes, ← mul_assoc, ← exp_add, cost]
  push_cast
  ring_nf

/-- The integral matrix is selected before the embedding. An arbitrary
complex automorphism preserves its entries, so only the scalar and the
input vector have to be transported. -/
theorem exists_map (ι : n ⊕ Unit ≃ n') (hr : ∀ j ∈ d.heights, j < Fintype.card n) :
    ∃ B : Matrix (WeylIndex n d.output) (WeylIndex n' d.input) ℤ,
      SpansBranchingMaps (fun _ : I => ι) d.twist d.twist (B.map (Int.cast : ℤ → ℂ)) ∧
      ∀ (σ : ℂ →+* ℂ) (z : I → ℂ) (N : ℝ), 0 < N → (∀ i, ‖σ (z i)‖ ^ 2 = N) →
      ∀ ξ : WeylIndex n' d.input → ℂ,
        √(weylNormSq (σ ∘ (d.scalar z • ((B.map (Int.cast : ℤ → ℂ)) *ᵥ ξ)))) ≤
          exp ((d.cost (Fintype.card n) N - d.marks.card * d.a * log N) / 2) *
            √(weylNormSq (σ ∘ ξ)) := by
  obtain ⟨B, -, h₁, h₂⟩ := d.exists_equivariant_map ι hr
  exact ⟨B, h₁, h₂⟩

end Restriction

end Colmez.Arch
