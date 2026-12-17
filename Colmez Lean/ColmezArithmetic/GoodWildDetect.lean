import ColmezArithmetic.GoodWildLift

/-!
# Detecting the companion action in the original Lie variables
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Ordinary
open Tate.LeadingCoefficient

variable {p h : ℕ} [Fact p.Prime] {I T : Type} [Fintype I] [Fintype T]
    {A : T → MvPowerSeries I ℂ_[p]}

theorem SplitCoordinates.detect (H : SplitCoordinates A) {F G : MvPowerSeries T ℂ_[p]}
    (he : ∀ i, coeff (Finsupp.single i 1) (F.subst A) =
      coeff (Finsupp.single i 1) (G.subst A)) (y : T) :
    coeff (Finsupp.single y 1) F = coeff (Finsupp.single y 1) G := by
  obtain ⟨B,hb,hs⟩ := H.section_exists
  have hB := hasSubst_of_constantCoeff_zero hb
  have hq : coeff (Finsupp.single y 1) ((F.subst A).subst B) =
      coeff (Finsupp.single y 1) ((G.subst A).subst B) := by
    rw [← coeff_first,← coeff_first,New.pderiv_subst hB,New.pderiv_subst hB,
      map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,origin_subst B hb,coeff_first,he]
  simpa only [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero H.origin) hB,
    hs,subst_self,id_eq] using hq

variable {d : ℕ → ℕ} {v : I → ℂ_[p]} {D : Coord h d → MvPowerSeries I ℂ_[p]}

/-- Each row is the initial smooth coordinate and its successive
pullbacks under the local uniformizer. -/
def IteratedRows (D : Coord h d → MvPowerSeries I ℂ_[p]) (v : I → ℂ_[p]) : Prop :=
  ∀ (s : Fin h) (n : ℕ) (hn : n+1 < d s),
    D ⟨s,⟨n+1,hn⟩⟩ = rescale v (D ⟨s,⟨n,by omega⟩⟩)

omit [Fintype I] in
theorem IteratedRows.first (H : IteratedRows D v) (s : Fin h) (hs : 0 < d s)
    (k : Fin (d s)) (i : I) :
    coeff (Finsupp.single i 1) (D ⟨s,k⟩) =
      v i ^ k.val * coeff (Finsupp.single i 1) (D ⟨s,⟨0,hs⟩⟩) := by
  obtain ⟨n,hn⟩ := k
  induction n with
  | zero => simp
  | succ n ih =>
    rw [H s n hn,coeff_rescale,
      Finsupp.prod_single_index (h := fun j k => v j ^ k) (pow_zero _),pow_one,ih]
    simp only [pow_succ',mul_assoc]

theorem IteratedRows.shift (H : IteratedRows D v) (hs : SplitCoordinates D)
    {P : Coord h d → MvPowerSeries (Coord h d) ℂ_[p]}
    (hp : ∀ x, (P x).subst D = rescale v (D x))
    (x y : Coord h d) (hn : (x.2 : ℕ) + 1 < d x.1) :
    coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0 := by
  obtain ⟨s,n,hn'⟩ := x
  let z : Coord h d := ⟨s,⟨n+1,hn⟩⟩
  have he : P ⟨s,⟨n,hn'⟩⟩ = X z := by
    apply hs.injective
    rw [hp,subst_X (hasSubst_of_constantCoeff_zero hs.origin)]
    exact (H s n hn).symm
  rw [he,coeff_X]
  by_cases hy : y = z
  · subst y; rw [ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]
  rw [ite_eq_right (fun he => hy (Finsupp.single_left_injective one_ne_zero he)),ite_eq_right]
  rintro ⟨ht,hk⟩
  obtain ⟨t,k⟩ := y
  have hts : t = s := Fin.ext ht
  subst t
  exact hy (by unfold z; congr 1; exact Fin.ext hk)

end Colmez.Local.Good
