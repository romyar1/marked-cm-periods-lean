import SharedLean.CM.Ramification
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ramification weights of an arbitrary test function

The same cutoff and counting argument work with coefficients in any
semiring. The weight at the identity has to vanish.
-/
noncomputable section
open Finset
open scoped Classical
namespace SharedLean.CM

variable {G R k : Type*} [Group G] [Fintype G] [CommRing R] [IsDedekindDomain R]
    [MulSemiringAction G R] [FaithfulSMul G R] [Semiring k] {P : Ideal R}

theorem weighted_breaks (hp : Prime P) (f : G → k) (h : f 1 = 0) :
    (∑ j ∈ range (ramificationCutoff G P), ∑ g : lowerGroup G P j, f g.val) =
      ∑ g : G, (multiplicity P (conjugateDifference g R) : k) * f g := by
  have he (j : ℕ) : (∑ g : lowerGroup G P j, f g.val) =
      ∑ g : G, if g ∈ lowerGroup G P j then f g else 0 := by
    rw [← sum_filter]
    symm
    exact sum_subtype _ (by simp) f
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : g = 1
  · subst g
    simp [h]
  have hle : multiplicity P (conjugateDifference g R) ≤ ramificationCutoff G P :=
    le_sup (f := fun y : G => multiplicity P (conjugateDifference y R)) (mem_univ g)
  have heq : {j ∈ range (ramificationCutoff G P) | g ∈ lowerGroup G P j} =
      range (multiplicity P (conjugateDifference g R)) := by
    ext j
    simp only [mem_filter, mem_range, lowerGroup_iff_lt hp hg]
    exact and_iff_right_of_imp fun hj => hj.trans_le hle
  rw [← sum_filter, heq, sum_const, card_range, nsmul_eq_mul]

end SharedLean.CM
