import ColmezArithmetic.GoodSource

/-!
# Cartier radius gains between successive marked Frobenius labels
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

variable (v w : InfinitePlace s.L)

def markedTerm (n : ℕ) : ℝ :=
  if (padicPrimeLift p (s.restricted M B p ι)).frob ^ (n + 1) • s.label M v ∈ s.localType M
  then (p.val : ℝ)⁻¹ ^ (n+1) else 0

omit [IsGalois ℚ K] in
theorem marked_hasSum (hp : ¬p.val ∣ a.Q) :
    HasSum (s.markedTerm M B p ι v) (s.radius M B p ι v) := by
  refine (residueRadius_hasSum (s.localType M) (s.label M v) p
    (s.restricted M B p ι)).congr_fun ?_
  intro n
  have he := residueExit_eq_one_sub (s.localType M) (s.label M v) p
    (s.restricted M B p ι) (n+1)
  have hr := congrArg (fun r : ℝ => 1 - r) he
  rw [sub_sub_cancel] at hr
  refine Eq.trans ?_ (congrArg (fun r : ℝ => r * (p.val : ℝ)⁻¹ ^ (n+1)) hr)
  rw [s.test_good M B p ι hp,markedTerm,exitsAt]
  split <;> simp

omit [IsGalois ℚ K] in
theorem radius_nonneg (v : InfinitePlace s.L) : 0 ≤ s.radius M B p ι v := by
  unfold radius residueRadius
  exact tsum_nonneg (fun _ => by positivity)

omit [IsGalois ℚ K] in
theorem radius_gain (hp : ¬p.val ∣ a.Q) {d : ℕ} (hd : 0 < d)
    (h : (padicPrimeLift p (s.restricted M B p ι)).frob ^ d • s.label M v = s.label M w) :
    1 + s.radius M B p ι w ≤ (p.val : ℝ) ^ d * s.radius M B p ι v := by
  have hs := s.marked_hasSum M B p ι v hp
  have ht := s.marked_hasSum M B p ι w hp
  have ha (n : ℕ) : s.markedTerm M B p ι v (n+d) =
      (p.val : ℝ)⁻¹ ^ d * s.markedTerm M B p ι w n := by
    rw [markedTerm,markedTerm,show n+d+1 = n+1+d by omega,pow_add,mul_smul,h,pow_add ((p.val : ℝ)⁻¹) (n+1) d]
    split <;> simp [mul_comm]
  have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hl : (p.val : ℝ)⁻¹ ^ d ≤ ∑ n ∈ range d, s.markedTerm M B p ι v n := by
    have he : s.markedTerm M B p ι v (d-1) = (p.val : ℝ)⁻¹ ^ d := by
      rw [markedTerm,Nat.sub_add_cancel hd,h,ite_eq_left (s.label_mem M w)]
    rw [← he]
    apply single_le_sum _ (mem_range.mpr (by omega : d-1 < d))
    intro n _
    unfold markedTerm
    split <;> positivity
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add d]
  simp_rw [ha]
  rw [tsum_mul_left,ht.tsum_eq]
  calc
    _ = (p.val : ℝ) ^ d * ((p.val : ℝ)⁻¹ ^ d +
          (p.val : ℝ)⁻¹ ^ d * s.radius M B p ι w) := by
      rw [mul_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hp0.ne',one_pow,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hl _) (by positivity)
end Colmez.ChosenBottom.Stage
