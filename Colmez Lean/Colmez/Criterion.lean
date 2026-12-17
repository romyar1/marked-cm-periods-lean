import Colmez.Types

/-! The one-sided criterion, Proposition 2.4. We use a double sum over
all types and all of their marks. Right translation moves each mark to
the chosen origin, so all terms have the one sign. This avoids having
to divide by the number of types or to count them twice. -/

noncomputable section
open scoped Classical ComplexOrder
open Finset SharedLean.CM
namespace Colmez
variable {G : Type*} [Group G] [Fintype G]

abbrev Functional (G : Type*) := (G → ℂ) →ₗ[ℂ] ℂ

/-- The difference Z(uᵛ,0) − P(u), with the inversion on the Z side only. -/
def discrepancy (P Z : Functional G) : Functional G := Z.comp dual - P

variable (c : Conjugation G)

/-- Theorem 1.1 on a fixed Galois group. The maps are evaluated only on
class functions satisfying the constant pair-sum condition. -/
def PeriodFormula (P Z : Functional G) : Prop :=
  ∀ u : G → ℂ, IsClass u → c.Balanced u → P u = Z (dual u)

/-- The average identity after the metric conversion in §2.3.
Its common positive denominator has been cleared. -/
def AverageZero (L : Functional G) : Prop :=
  ∑ S : c.CMType, L (total S.val) = 0

def OneSign (L : Functional G) : Prop :=
  ∀ S : c.CMType, 1 ∈ S.val → 0 ≤ L (marked S.val (1 : G))

theorem marked_rebase (S : c.CMType) (τ : G) :
    marked (c.rebase S τ).val (1 : G) = (marked S.val τ : G → ℂ) := by
  unfold marked
  congr 1
  funext g
  change ind (c.rebase S τ).val (g * 1) = ind S.val (g * τ)
  rw [mul_one]
  by_cases h : g * τ ∈ S.val <;> simp [ind, Conjugation.rebase, h]

theorem all_marks_zero (L : Functional G) (hav : AverageZero c L)
    (hs : OneSign c L) (S : c.CMType) (τ : G) (hτ : τ ∈ S.val) :
    L (marked S.val τ) = 0 := by
  have hp (T : c.CMType) (t : G) (ht : t ∈ univ.filter (· ∈ T.val)) :
      0 ≤ L (marked T.val t) := by
    rw [← marked_rebase c T t]
    apply hs
    change 1 * t ∈ T.val
    simpa only [one_mul] using (mem_filter.mp ht).2
  have nn (T : c.CMType) (_ : T ∈ univ) : 0 ≤ L (total T.val) := by
    rw [total, map_sum]
    exact sum_nonneg (hp T)
  have h := (sum_eq_zero_iff_of_nonneg nn).mp hav S (mem_univ S)
  rw [total, map_sum] at h
  exact (sum_eq_zero_iff_of_nonneg (hp S)).mp h τ (mem_filter.mpr ⟨mem_univ _, hτ⟩)

theorem indicator_zero (L : Functional G) (h1 : L 1 = 0)
    (hav : AverageZero c L) (hs : OneSign c L) (S : c.CMType) :
    L (av (ind S.val)) = 0 := by
  have h (T : c.CMType) (ht : 1 ∈ T.val) : L (av (ind T.val)) = 0 := by
    have e : (markedRaw T.val (1 : G) : G → ℂ) = ind T.val := by
      funext g
      change ind T.val (g * 1) = _
      rw [mul_one]
    simpa only [marked, e] using all_marks_zero c L hav hs T 1 ht
  by_cases ho : 1 ∈ S.val
  · exact h S ho
  have e : ind (c.opposite S).val = 1 - ind S.val := by
    funext x
    by_cases hx : x ∈ S.val <;> simp [ind, Conjugation.opposite, hx]
  have he := h (c.opposite S) ho
  simpa [e, h1] using he

omit [Fintype G] in
/-- Changing the choice at exactly one conjugate pair. -/
theorem change_sign (S : c.CMType) (x : G) :
    ind (c.chooseAt S x).val - ind (c.chooseAt S (c.val * x)).val =
      ind {x} - ind {c.val * x} := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [Conjugation.chooseAt, ind, Ne.symm (c.moves x)]
  by_cases hc : y = c.val * x
  · subst y
    simp [Conjugation.chooseAt, ind]
  simp [Conjugation.chooseAt, ind, hc, hy]

/-- The span argument takes place before averaging. In particular there
is no assumption that a point mass and its inverse have the same image. -/
theorem balanced_vanish (L : Functional G) (h1 : L 1 = 0)
    (hind : ∀ S : c.CMType, L (ind S.val) = 0)
    {u : G → ℂ} (hu : c.Balanced u) : L u = 0 := by
  obtain ⟨S⟩ := c.type_exists
  have point (x : G) : L (ind {x}) = L (ind {c.val * x}) := by
    rw [← sub_eq_zero, ← map_sub, ← change_sign c S x, map_sub, hind, hind, sub_zero]
  have expand (f : G → ℂ) : L f = ∑ x : G, f x * L (ind {x}) := by
    have e : f = ∑ x : G, f x • ind ({x} : Set G) := by
      funext y
      simp [Finset.sum_apply, ind]
    calc
      L f = L (∑ x : G, f x • ind ({x} : Set G)) := congrArg L e
      _ = _ := by simp [map_sum]
  have eq : L u = L (fun x => u (c.val * x)) := by
    rw [expand, expand (fun x => u (c.val * x))]
    exact Fintype.sum_equiv (Equiv.mulLeft c.val) _ _ (by intro x; simp [← point x])
  obtain ⟨k, hk⟩ := hu
  have he : u + (fun x => u (c.val * x)) = k • (1 : G → ℂ) := by
    funext x
    simp [hk]
  apply add_self_eq_zero.mp
  calc
    L u + L u = L (u + (fun x => u (c.val * x))) := by rw [map_add, ← eq]
    _ = 0 := by rw [he, map_smul, h1, smul_zero]

/-- The finite-group implication in Proposition 2.4, for complex coefficients. -/
theorem oneSign_vanish (L : Functional G) (h1 : L 1 = 0)
    (hav : AverageZero c L) (hs : OneSign c L)
    {u : G → ℂ} (hc : IsClass u) (hu : c.Balanced u) : L u = 0 := by
  have h := balanced_vanish c (L.comp av) (by simp [h1])
    (indicator_zero c L h1 hav hs) hu
  simpa only [LinearMap.comp_apply, av_of_class hc] using h

theorem period_iff_oneSign (P Z : Functional G) (h1 : P 1 = Z 1)
    (hav : AverageZero c (discrepancy P Z)) :
    PeriodFormula c P Z ↔ OneSign c (discrepancy P Z) := by
  constructor
  · intro h S _
    have e := h _ (av_class (markedRaw S.val (1 : G))) ⟨1, c.marked_pair S 1⟩
    change 0 ≤ Z (dual (av (markedRaw S.val (1 : G)))) - P (av (markedRaw S.val (1 : G)))
    rw [e, sub_self]
  · intro hs u hc hu
    have hz : discrepancy P Z 1 = 0 := sub_eq_zero.mpr h1.symm
    exact (sub_eq_zero.mp (oneSign_vanish c _ hz hav hs hc hu)).symm

theorem period_iff_oppositeSign (P Z : Functional G) (h1 : P 1 = Z 1)
    (hav : AverageZero c (discrepancy P Z)) :
    PeriodFormula c P Z ↔ OneSign c (-discrepancy P Z) := by
  constructor
  · intro h S _
    have e := h _ (av_class (markedRaw S.val (1 : G))) ⟨1, c.marked_pair S 1⟩
    change 0 ≤ -(Z (dual (av (markedRaw S.val (1 : G)))) - P (av (markedRaw S.val (1 : G))))
    rw [e, sub_self, neg_zero]
  · intro hs u hc hu
    have hz : discrepancy P Z 1 = 0 := sub_eq_zero.mpr h1.symm
    have hn : AverageZero c (-discrepancy P Z) := by
      unfold AverageZero at *
      simp [sum_neg_distrib, hav]
    have h := oneSign_vanish c _ (by simp [hz]) hn hs hc hu
    exact (sub_eq_zero.mp (neg_eq_zero.mp h)).symm

end Colmez
