import ColmezArithmetic.GoodOrbitSpan
import ColmezArithmetic.GoodSpan

/-!
# Integral actions on differentials from the original smooth parameters
-/

noncomputable section
namespace Colmez.Local.Good

open New Finset MvPowerSeries Ordinary SmoothChart Tate.FormalInverse
open scoped Classical

variable {I T A : Type} [Fintype T] {p : ℕ} [Fact p.Prime]

theorem differential_apply (J : Matrix T I ℂ_[p]) (c : T → valRingCp p) (i : I) :
    differential J c i = ∑ k, (c k : ℂ_[p]) * J k i := rfl

theorem differential_single (J : Matrix T I ℂ_[p]) (t : T) :
    differential J (Pi.single t 1) = J t := by
  funext i
  rw [differential_apply,Finset.sum_eq_single t]
  · rw [Pi.single_eq_same,Subring.coe_one,one_mul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,Subring.coe_zero,zero_mul]
  · simp

theorem cyclicDifferential_of_span {J : Matrix T I ℂ_[p]} {α : A → I → ℂ_[p]}
    {w : T → valRingCp p} {c : A → T → valRingCp p}
    (hc : ∀ a, differential J (c a) = α a * differential J w)
    (ht : Submodule.span (valRingCp p) (Set.range c) = ⊤) :
    CyclicDifferential J α := by
  have hs := congrArg (Submodule.map (differential J)) ht
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top] at hs
  simp only [Function.comp_def,hc] at hs
  refine ⟨w,fun t => ?_⟩
  rw [hs]
  exact ⟨_,differential_single J t⟩

theorem differential_stable {J : Matrix T I ℂ_[p]} {v : I → ℂ_[p]}
    (D : Matrix T T (valRingCp p)) (hD : ∀ t, differential J (D t) = v * J t)
    (c : T → valRingCp p) :
    ∃ d : T → valRingCp p, differential J d = v * differential J c := by
  refine ⟨∑ t, c t • D t,?_⟩
  rw [map_sum]
  ext i
  rw [Finset.sum_apply,Pi.mul_apply]
  change _ = v i * (∑ t, (c t : ℂ_[p]) * J t i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul,hD]
  exact mul_left_comm (c t : ℂ_[p]) (v i) (J t i)

theorem SmoothAction.differential_stable [Fintype I] [DecidableEq I]
    {P : Parameters I T p} {v : I → ℂ_[p]} (h : SmoothAction P v)
    (c : T → valRingCp p) :
    ∃ d : T → valRingCp p, differential (jac P.u) d = v * differential (jac P.u) c := by
  choose D hD using fun t => (mem_iff _ _).mp (h t)
  have h₀ (t : T) : (rescale v (P.u t)).constantCoeff = 0 := by simp [P.zero]
  have he := jacobian_lift (P := P) h₀ hD
  rw [jac_rescale] at he
  refine Colmez.Local.Good.differential_stable (jac D) ?_ c
  intro t
  ext i
  have ha := congrArg (fun J => J t i) he.symm
  change ((jac D).map (valRingCp p).subtype * jac P.u) t i =
    (jac P.u * Matrix.diagonal v) t i at ha
  rw [Matrix.mul_diagonal,Matrix.mul_apply] at ha
  rw [Pi.mul_apply,mul_comm]
  exact ha

end Colmez.Local.Good
