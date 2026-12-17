import ColmezArithmetic.GoodSlope
import ColmezArithmetic.GoodProduct

/-!
# The primitive factorization of the full bivariate series through a jet

Both coordinate axes are included here. On a normalized biform
their projections are one, so they can be removed separately.
-/

noncomputable section
namespace Colmez.Local.Good

open MvPowerSeries MatrixCongruence Fixed Finset

def directions (H : ℕ) : Finset (ℕ × ℕ) :=
  ((range (H + 1)) ×ˢ (range (H + 1))).filter (fun i => i.1.Coprime i.2)

def grading (i : ℕ × ℕ) := slope i.1 i.2

theorem slope_unique {a b c d : ℕ} (hab : a.Coprime b) (hcd : c.Coprime d)
    (he : c*b = d*a) : c = a ∧ d = b := by
  constructor
  · exact Nat.dvd_antisymm (hcd.dvd_of_dvd_mul_right (by rw [mul_comm,← he]; exact dvd_mul_right _ _))
      (hab.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _))
  · exact Nat.dvd_antisymm
      (hcd.symm.dvd_of_dvd_mul_right (by rw [mul_comm,he]; exact dvd_mul_right _ _))
      (hab.symm.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_left _ _))

theorem primitive_multiple {r s : ℕ} (hc : r.Coprime s) {d : Bool →₀ ℕ} (hd : d ≠ 0)
    (hw : slope r s d = 0) : ∃ n, 0 < n ∧ multiples r s n = d := by
  have he : ∃ n, multiples r s n = d := by
    by_cases hr : r = 0
    · subst r
      have hs : s = 1 := by simpa using hc
      subst s
      have hx : d false = 0 := by simpa using (slope_zero_iff d).mp hw
      exact ⟨d true,by rw [multiples_apply, zero_mul,one_mul,← hx,bideg_eta]⟩
    exact eq_multiple (Nat.pos_of_ne_zero hr) hc hw
  obtain ⟨n,hn⟩ := he
  exact ⟨n, Nat.pos_of_ne_zero (by intro h; subst n; simp [hd.symm] at hn), hn⟩

theorem grading_strict {i j : ℕ × ℕ} (hi : i.1.Coprime i.2) (hj : j.1.Coprime j.2)
    (hne : j ≠ i) : StrictSign (grading i) (grading j) := by
  have hw : grading i (bideg j.1 j.2) ≠ 0 := by
    intro he
    rw [grading,slope_zero_iff,bideg_false,bideg_true] at he
    exact hne (Prod.ext (slope_unique hi hj he).1 (slope_unique hi hj he).2)
  have ha (d : Bool →₀ ℕ) (hd : d ≠ 0) (h : grading j d = 0) :
      ∃ n : ℕ, 0 < n ∧ grading i d = n * grading i (bideg j.1 j.2) := by
    obtain ⟨n,hn,rfl⟩ := primitive_multiple hj hd h
    refine ⟨n,hn,?_⟩
    simp only [grading,slope,AddMonoidHom.coe_mk,ZeroHom.coe_mk,multiples_apply,
      bideg_false,bideg_true,Nat.cast_mul]
    ring
  rcases lt_or_gt_of_ne hw with h | h
  · right
    intro d hd he
    obtain ⟨n,hn,hg⟩ := ha d hd he
    rw [hg]; exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) h
  · left
    intro d hd he
    obtain ⟨n,hn,hg⟩ := ha d hd he
    rw [hg]; exact mul_pos (by exact_mod_cast hn) h

theorem directions_cover (H : ℕ) (d : Bool →₀ ℕ) (hd : d ≠ 0) (hb : d.degree ≤ H) :
    ∃ i ∈ directions H, grading i d = 0 := by
  let g := Nat.gcd (d false) (d true)
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => by
    have he := Nat.gcd_eq_zero_iff.mp h
    exact hd (by rw [← bideg_eta d,he.1,he.2,bideg_zero])
  refine ⟨(d false / g,d true / g), mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,
    Nat.coprime_div_gcd_div_gcd hg⟩,?_⟩
  · exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      ((Finsupp.le_degree false d).trans hb)))
  · exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      ((Finsupp.le_degree true d).trans hb)))
  · rw [grading,slope_zero_iff]
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_comm]

theorem product_directions {K : Type} [Field K] (H : ℕ) {F : MvPowerSeries Bool K}
    (hf : F.constantCoeff = 1) :
    jet H F = jet H (∏ i ∈ directions H, balanced (grading i) F) :=
  factorization _ _ (fun _ hi _ hj hne =>
    grading_strict (mem_filter.mp hi).2 (mem_filter.mp hj).2 hne) H hf (directions_cover H)

end Colmez.Local.Good
