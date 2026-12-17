import ColmezArithmetic.GoodIdentity

/-!
# Distributing a cubical second difference over finite sums
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries Fixed Finset

variable {K I σ A : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {F : MvPowerSeries I K} {X : A → I → MvPowerSeries σ K} {Y : I → MvPowerSeries σ K}

omit [Fintype I] in
theorem Admissible.sum (hx : ∀ a, Admissible (X a)) (s : Finset A) :
    Admissible (∑ a ∈ s, X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact admissible_zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hx a).add ih

theorem Cubical.sum (h : Cubical F) (hf : F.constantCoeff = 1)
    (hx : ∀ a, Admissible (X a)) (hy : Admissible Y) (s : Finset A) :
    Equivalent (difference F (∑ a ∈ s, X a) Y) (∏ a ∈ s, difference F (X a) Y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty,difference_zero hf hy]
    exact .refl _
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (h.add hf (hx a) (Admissible.sum hx s) hy).trans ((Equivalent.refl _).mul ih)

theorem Cubical.sum_right (h : Cubical F) (hf : F.constantCoeff = 1)
    (hx : ∀ a, Admissible (X a)) (hy : Admissible Y) (s : Finset A) :
    Equivalent (difference F Y (∑ a ∈ s, X a)) (∏ a ∈ s, difference F Y (X a)) := by
  rw [difference_comm]
  simp_rw [difference_comm F Y]
  exact h.sum hf hx hy s

theorem equiv_prod {P Q : A → MvPowerSeries σ K}
    (h : ∀ a, Equivalent (P a) (Q a)) (s : Finset A) :
    Equivalent (∏ a ∈ s, P a) (∏ a ∈ s, Q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact .refl _
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha]; exact (h a).mul ih

end Colmez.Local.Good
