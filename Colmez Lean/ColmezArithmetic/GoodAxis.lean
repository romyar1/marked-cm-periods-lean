import ColmezArithmetic.GoodSubstitution

/-!
# Removing the two coordinate axes from the bivariate factorization
-/

noncomputable section
namespace Colmez.Local.Good

open New MatrixCongruence MvPowerSeries Fixed Finset

variable {p : ℕ} [Fact p.Prime] {F : MvPowerSeries Bool ℂ_[p]} {r s : ℕ}

/-- Independent restriction to either axis gives the unit series. -/
def VanishingAxes (F : MvPowerSeries Bool ℂ_[p]) : Prop :=
  rescale (pair 1 0) F = 1 ∧ rescale (pair 0 1) F = 1

theorem balanced_axis (hf : F.constantCoeff = 1) (ha : VanishingAxes F)
    (hc : r.Coprime s) (h0 : r = 0 ∨ s = 0) : balanced (slope r s) F = 1 := by
  let v := if r = 0 then pair (0 : ℂ_[p]) 1 else pair (1 : ℂ_[p]) 0
  have hv : rescale v F = 1 := by
    unfold v
    split
    · exact ha.2
    · exact ha.1
  have hid : rescale v (balanced (slope r s) F) = balanced (slope r s) F := by
    ext d
    rw [coeff_rescale,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_bool]
    by_cases hw : slope r s d = 0
    · rw [slope_zero_iff] at hw
      rcases h0 with h|h
      · subst r
        have hs : s = 1 := by simpa using hc
        subst s
        have hd : d false = 0 := by simpa using hw
        simp [v,pair,hd]
      · subst s
        have hr : r = 1 := by simpa using hc
        subst r
        have hd : d true = 0 := by simpa using hw.symm
        simp [v,pair,hd]
    · simp only [balanced_support _ hf hw,mul_zero]
  rw [← hid, ← balanced_rescale _ hf, hv]
  exact balanced_positive (by simp) (fun d hd _ => by simp [coeff_one,hd])

def interior (H : ℕ) : Finset (ℕ × ℕ) :=
  (directions H).filter (fun d => 0 < d.1 ∧ 0 < d.2)

theorem interior_mem {H : ℕ} {d : ℕ × ℕ} (hd : d ∈ interior H) :
    0 < d.1 ∧ 0 < d.2 ∧ d.1.Coprime d.2 ∧ d.1 ≤ H ∧ d.2 ≤ H := by
  obtain ⟨hj,hx,hy⟩ := mem_filter.mp hd
  obtain ⟨hb,hc⟩ := mem_filter.mp hj
  obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
  exact ⟨hx,hy,hc,Nat.le_of_lt_succ (mem_range.mp hb₁),Nat.le_of_lt_succ (mem_range.mp hb₂)⟩

theorem jet_interior (hf : F.constantCoeff = 1) (ha : VanishingAxes F) (H : ℕ) :
    jet H F = jet H (∏ d ∈ interior H, balanced (grading d) F) := by
  rw [product_directions H hf]
  congr 1
  symm
  refine prod_subset (filter_subset _ _) ?_
  intro d hd hn
  apply balanced_axis hf ha (mem_filter.mp hd).2
  exact or_iff_not_imp_left.mpr (fun hx => by
    by_contra hy
    exact hn (mem_filter.mpr ⟨hd,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy⟩))

end Colmez.Local.Good
