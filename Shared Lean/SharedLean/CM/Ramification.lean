import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lower groups and differences of conjugates

For an action on a Dedekind domain, the exponent of the ideal generated
by all differences counts the levels of the congruence filtration.
The identity is excluded whenever an exponent is used. The resulting
finite cutoff works simultaneously for all subsets avoiding the identity.
-/
noncomputable section
open Finset
open scoped Classical
namespace SharedLean.CM
variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

def conjugateDifference (g : G) (R : Type*) [CommRing R] [MulSemiringAction G R] : Ideal R :=
  Ideal.span (Set.range fun x : R => g • x - x)

def lowerGroup (G : Type*) [Group G] [MulSemiringAction G R] (P : Ideal R) (j : ℕ) :
    Subgroup G := (P ^ (j + 1)).inertia G

@[simp] theorem lowerGroup_zero (G : Type*) [Group G] [MulSemiringAction G R] (P : Ideal R) :
    lowerGroup G P 0 = P.inertia G := by simp [lowerGroup]

theorem lowerGroup_iff (g : G) (P : Ideal R) (j : ℕ) :
    g ∈ lowerGroup G P j ↔ conjugateDifference g R ≤ P ^ (j + 1) := by
  rw [conjugateDifference, Ideal.span_le]
  change (∀ x : R, g • x - x ∈ P ^ (j + 1)) ↔ _
  exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h ⟨x, rfl⟩⟩

variable [FaithfulSMul G R]

theorem conjugateDifference_ne_bot {g : G} (hg : g ≠ 1)
    (R : Type*) [CommRing R] [MulSemiringAction G R] [FaithfulSMul G R] :
    conjugateDifference g R ≠ ⊥ := by
  intro he
  apply hg
  apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
  intro x
  have h : g • x - x ∈ conjugateDifference g R := Ideal.subset_span ⟨x, rfl⟩
  rw [he, Ideal.mem_bot, sub_eq_zero] at h
  rw [one_smul, h]

variable [IsDedekindDomain R] {P : Ideal R}

theorem lowerGroup_iff_lt (hp : Prime P) {g : G} (hg : g ≠ 1) (j : ℕ) :
    g ∈ lowerGroup G P j ↔ j < multiplicity P (conjugateDifference g R) := by
  have hf := FiniteMultiplicity.of_prime_left hp (conjugateDifference_ne_bot hg R)
  rw [lowerGroup_iff, ← Ideal.dvd_iff_le, hf.pow_dvd_iff_le_multiplicity]
  exact Nat.succ_le_iff

variable [Fintype G]

def ramificationCutoff (G : Type*) [Group G] [Fintype G] [MulSemiringAction G R]
    (P : Ideal R) : ℕ := univ.sup fun g : G => multiplicity P (conjugateDifference g R)

theorem lowerGroup_trivial (hp : Prime P) {j : ℕ} (hj : ramificationCutoff G P ≤ j) :
    lowerGroup G P j = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra h
  have hle : multiplicity P (conjugateDifference g R) ≤ ramificationCutoff G P :=
    le_sup (f := fun h : G => multiplicity P (conjugateDifference h R)) (mem_univ g)
  exact (not_lt.mpr (hle.trans hj)) ((lowerGroup_iff_lt hp h j).mp hg)

/-- Count the contribution of any collection of nonidentity elements,
including all the higher groups at wild primes. -/
theorem sum_breaks (hp : Prime P) (s : Finset G) (h1 : 1 ∉ s) :
    ∑ g ∈ s, multiplicity P (conjugateDifference g R) =
      ∑ j ∈ range (ramificationCutoff G P),
        ∑ g : lowerGroup G P j, if g.val ∈ s then 1 else 0 := by
  have he (j : ℕ) :
      (∑ g : lowerGroup G P j, if g.val ∈ s then 1 else 0 : ℕ) =
        ∑ g ∈ s, if g ∈ lowerGroup G P j then 1 else 0 := by
    rw [← sum_subtype (univ.filter (· ∈ lowerGroup G P j)) (by simp)
      (fun g : G => if g ∈ s then (1 : ℕ) else 0), ← card_filter, ← card_filter]
    congr 1
    ext g
    simp [and_comm]
  simp_rw [he]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun g hg => ?_
  have hne : g ≠ 1 := fun h => h1 (h ▸ hg)
  have hle : multiplicity P (conjugateDifference g R) ≤ ramificationCutoff G P :=
    le_sup (f := fun h : G => multiplicity P (conjugateDifference h R)) (mem_univ g)
  rw [← card_filter, show {j ∈ range (ramificationCutoff G P) | g ∈ lowerGroup G P j} =
      range (multiplicity P (conjugateDifference g R)) from ?_, card_range]
  ext j
  simp only [mem_filter, mem_range, lowerGroup_iff_lt hp hne]
  exact and_iff_right_of_imp fun h => h.trans_le hle

end SharedLean.CM
