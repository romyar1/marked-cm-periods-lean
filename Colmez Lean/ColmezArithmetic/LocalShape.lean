import ColmezArithmetic.LocalSelection

/-!
# From individual column counts to uniform stage allowances
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)
    (L : Local.Family I p.val)

/-- The column table in the form needed by the two finite-place
arguments. The height-one equality applies to the marked places. -/
structure LocalShape : Prop where
  height : 1 < Fintype.card L.m
  rank : Fintype.card L.m ≤ rankMax x
  long : ∀ i ∈ s.sources e, L.κ i 1 = Scales.a a.Q x
  short : ∀ i ∉ s.sources e,
    L.cost i ≤ (Scales.a a.Q x : ℝ) / (Y x : ℝ) + (x : ℝ) ^ 60
  count : ∀ i, Local.count L.κ (Fintype.card L.m) i ≤
    (if i ∈ s.sources e then Scales.a a.Q x else 0) + k x * o a.Q x + x ^ 60

namespace LocalShape

variable {s p e L}
omit [IsGalois ℚ K] in
theorem long_boxes (q : s.LocalShape p e L) (i : I) (hi : i ∈ s.sources e) :
    Scales.a a.Q x ≤ Local.count L.κ (Fintype.card L.m) i := by
  have h := Finset.single_le_sum (f := fun h => h * L.κ i h) (fun h _ => Nat.zero_le _)
    (mem_range.mpr q.height)
  simpa [q.long i hi, Local.count] using h

omit [IsGalois ℚ K] in
theorem short_boxes (q : s.LocalShape p e L) (D : Budget a) (hx : 1 ≤ x)
    (i : I) (hi : i ∉ s.sources e) :
    (Local.count L.κ (Fintype.card L.m) i : ℝ) ≤
      k x * (o a.Q x : ℝ) + (x : ℝ) ^ D.n := by
  have h := q.count i
  rw [ite_eq_right hi, zero_add] at h
  exact_mod_cast h.trans (Nat.add_le_add_left
    (Nat.pow_le_pow_right hx (le_trans (by decide : 60 ≤ 61) D.large)) _)

omit [IsGalois ℚ K] in
theorem total (q : s.LocalShape p e L) :
    New.boxes L.κ (Fintype.card L.m) ≤ Scales.boxes a.Q s.f x := by
  have h : New.boxes L.κ (Fintype.card L.m) ≤
      ∑ _i : I, (Scales.a a.Q x + k x * o a.Q x + x ^ 60) := by
    refine Finset.sum_le_sum fun i _ => (q.count i).trans ?_
    split <;> omega
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_congr e] at h
  exact h.trans (Nat.le_add_left _ _)

omit [IsGalois ℚ K] in
theorem variable_count (q : s.LocalShape p e L) :
    Fintype.card (I × L.m × L.n) ≤ s.f * rankMax x ^ 3 := by
  have hn : Fintype.card L.n ≤ Fintype.card L.m := (L.fits (e.symm s.w)).1
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr e]
  apply Nat.mul_le_mul_left
  have he : 1 ≤ rankMax x := q.height.le.trans q.rank
  calc
    _ ≤ rankMax x * rankMax x := Nat.mul_le_mul q.rank (hn.trans q.rank)
    _ ≤ _ := by simpa only [sq] using Nat.pow_le_pow_right he (by decide : 2 ≤ 3)

omit [IsGalois ℚ K] in
theorem digit (q : s.LocalShape p e L) :
    (↑(Fintype.card I * Fintype.card L.m ^ 3 : ℕ) : ℝ) ≤ (s.f : ℝ) * rankMax x ^ 3 := by
  rw [Fintype.card_congr e]
  exact_mod_cast Nat.mul_le_mul_left s.f (Nat.pow_le_pow_left q.rank 3)

end LocalShape

/-- Geometric information used at p dividing Q. The allowed extra
scale is zero at the marked places and at most c elsewhere. -/
def FixedDisc (D : Budget a) : Prop :=
  ∃ t : I → ℂ_[p.val], (∀ i, (p.val : ℝ) ^ (-(s.radius M B p ι (e i) +
    if i ∈ s.sources e then 0 else D.c p.val)) ≤ ‖t i‖) ∧
    ∀ j, MatrixCongruence.IntegralThrough (valRingCp p.val) (Scales.boxes a.Q s.f x)
      ((L.F j).rescale fun v => t v.1)

theorem fixed_family (D : Budget a) (hx : 1 ≤ x) (q : s.LocalShape p e L)
    (hd : s.FixedDisc M B p ι e L D) :
    L.Fixed (s.sources e) (Scales.boxes a.Q s.f x) (s.f * rankMax x ^ 3)
      (Scales.a a.Q x) (D.c p.val) (k x * (o a.Q x : ℝ) + (x : ℝ) ^ D.n)
      (localExit p (Y x) (s.fraction M B p ι)) := by
  obtain ⟨t, ht, hj⟩ := hd
  refine ⟨q.total, q.variable_count, q.long_boxes, q.short_boxes D hx, t, ?_, hj⟩
  intro i
  apply le_trans _ (ht i)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le)
  by_cases hi : i ∈ s.sources e
  · simp only [hi, ↓reduceIte]
    linarith [s.long_radius M B p ι ((s.mem_sources e i).mp hi)]
  · simp only [hi, ↓reduceIte]
    linarith [s.radius_le M B p ι (e i)]

/-- Geometric information at a good prime. The change of directions
and the integral transformed jets are constructed internally. -/
def GoodFrame (hp : ¬p.val ∣ a.Q) : Prop :=
  ∀ h : s.Separated M B p ι e, ∃ t : I → ℂ_[p.val],
    (∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) ∧
    ∀ u : Local.Lists I L.n L.m (valRingCp p.val),
      ∃ F : Local.Frame (s.plan M B p ι e hp h) (Scales.boxes a.Q s.f x) u,
        ∀ j, F.Translated (Local.pullback (Local.scaled t u) (L.F j))

theorem good_family (hp : ¬p.val ∣ a.Q) (q : s.LocalShape p e L)
    (hg : s.GoodFrame M B p ι e L hp) (h : s.Separated M B p ι e) :
    L.Good (s.plan M B p ι e hp h) (Scales.boxes a.Q s.f x)
      (Scales.a a.Q x) ((s.f : ℝ) * rankMax x ^ 3) := by
  obtain ⟨t, ht, hF⟩ := hg h
  exact ⟨q.height, q.total, q.digit, q.long, t, s.plan_scale M B p ι e hp h t ht, hF⟩

end Colmez.ChosenBottom.Stage
