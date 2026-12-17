import ColmezArithmetic.GoodRowDigits
import SharedLean.CM.LocalGenerator

/-!
# Polynomial approximants along a ramified row
-/

noncomputable section
namespace Colmez.Local.Good

open New Filter Topology IsLocalRing Polynomial SharedLean.CM
open scoped Classical

variable {I A : Type} [CommRing A] [IsDedekindDomain A] {p q : ℕ} [Fact p.Prime]

/-- Build the desired congruence one layer at a time. The chosen
lift of a digit is free to depend on the requested real precision. -/
theorem row_approximation (S : Finset I) (φ : I → A →+* valRingCp p)
    {w : Ideal A} (hw : w.IsMaximal) (hw' : w ≠ ⊥)
    {z : A} (hz : z ∈ w) (hz' : z ∉ w ^ 2)
    (hq : 1 < q) (hd : p ∣ q) (hf : ∀ x : A, x ^ q - x ∈ w)
    (hr : ∀ i ∈ S, ∀ j ∈ S, ∀ b, ‖(φ i b : ℂ_[p]) - φ j b‖ < 1)
    (x : A) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ (y : A) (P : (valRingCp p)[X]), x - y ∈ w ^ n ∧
      ∀ i ∈ S, ‖(φ i y : ℂ_[p]) - (eval (φ i z) P).val‖ < ε := by
  induction n with
  | zero => exact ⟨0,0,by rw [pow_zero,Ideal.one_eq_top]; trivial,by intro i hi; simpa using hε⟩
  | succ n ih =>
    obtain ⟨y,P,hy,hP⟩ := ih
    rw [← uniformizer_layer hw hw' hz hz' n] at hy
    obtain ⟨u,hu,r,hr',he⟩ := Submodule.mem_sup.mp hy
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨a,c,ha,hc⟩ := lift_row_digit S φ w hq hd hf hr b hε
    refine ⟨y+a*z^n,P+C c*X^n,?_,fun i hi => ?_⟩
    · rw [← sub_sub,← he,pow_succ]
      rw [pow_succ] at hr'
      have h := (w^n*w).add_mem (Ideal.mul_mem_mul (Ideal.pow_mem_pow hz n) ha) hr'
      convert h using 1
      ring
    rw [map_add,map_mul,map_pow,eval_add,eval_mul,eval_C,eval_pow,eval_X,
      Subring.coe_add,Subring.coe_add,Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,
      add_sub_add_comm,← sub_mul]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    refine max_lt (hP i hi) ?_
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (mem_valRingCp.mp (φ i z).prop))).trans_lt (hc i hi)

end Colmez.Local.Good
