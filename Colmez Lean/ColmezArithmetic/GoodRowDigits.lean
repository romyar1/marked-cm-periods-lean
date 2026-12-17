import ColmezArithmetic.GoodLocalMap
import ColmezArithmetic.GoodTeichLimit

/-!
# Uniform lifts of a shared digit on a Frobenius row
-/

noncomputable section
namespace Colmez.Local.Good

open New Filter Topology IsLocalRing Finset
open scoped Classical

variable {I A : Type} [CommRing A] {p q : ℕ} [Fact p.Prime]

/-- Two integral lifts of the same digit approach one another under
iteration of a power divisible by p, also when both reduce to zero. -/
theorem same_digit_limit {x y : valRingCp p}
    (hx : ‖(x : ℂ_[p]) - y‖ < 1) (hd : p ∣ q) (hq : 1 < q) :
    Tendsto (fun n : ℕ => ‖(x : ℂ_[p]) ^ (q ^ n) - (y : ℂ_[p]) ^ (q ^ n)‖)
      atTop (𝓝 0) := by
  rcases (mem_valRingCp.mp y.prop).lt_or_eq with hy | hy
  · have h : ‖(x : ℂ_[p])‖ < 1 := by
      simpa using (IsUltrametricDist.norm_add_le_max ((x : ℂ_[p]) - y) y).trans_lt
        (max_lt hx hy)
    simpa using ((teich_zero_limit hq h).sub (teich_zero_limit hq hy)).norm
  have hne : (y : ℂ_[p]) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hy.symm)
  have hdiv : ‖(x : ℂ_[p]) / y - 1‖ < 1 := by
    simpa [div_sub_one hne,hy] using hx
  have he := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pow_pow_of_norm_sub_one_lt hdiv hd)
  simpa only [div_pow,div_sub_one (pow_ne_zero _ hne),norm_div,norm_pow,hy,
    one_pow,div_one] using he

/-- A prescribed digit modulo the chosen prime can be lifted so
that all its conjugates in the row are as close as requested to
the same coefficient in the valuation ring. -/
theorem lift_row_digit (S : Finset I) (φ : I → A →+* valRingCp p) (w : Ideal A)
    (hq : 1 < q) (hd : p ∣ q) (hf : ∀ x : A, x ^ q - x ∈ w)
    (hr : ∀ i ∈ S, ∀ j ∈ S, ∀ b, ‖(φ i b : ℂ_[p]) - φ j b‖ < 1)
    (b : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : A) (c : valRingCp p), b - u ∈ w ∧ ∀ i ∈ S, ‖(φ i u : ℂ_[p]) - c‖ < ε := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · exact ⟨b,0,by simp,by simp⟩
  have he (i : I) (hi : i ∈ S) :
      ∀ᶠ n : ℕ in atTop, ‖(φ i b : ℂ_[p]) ^ (q ^ n) - (φ j b : ℂ_[p]) ^ (q ^ n)‖ < ε :=
    (same_digit_limit (hr i hi j hj b) hd hq).eventually (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := ((eventually_all_finset S).mpr he).exists
  refine ⟨b ^ (q ^ n),φ j b ^ (q ^ n),?_,fun i hi => ?_⟩
  · clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_mul]
      simpa using w.sub_mem ih (hf (b ^ (q ^ n)))
  · rw [map_pow,Subring.coe_pow,Subring.coe_pow]
    exact hn i hi

end Colmez.Local.Good
