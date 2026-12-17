import ColmezArithmetic.GoodSmoothNatural

/-!
# Specializing a comparison unit in three copies of the smooth chart
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {x y z : I → ℂ_[p]}

def diagonals (x y z : I → ℂ_[p]) : Triple I → MvPowerSeries I ℂ_[p] :=
  blocks (act x X) (act y X) (act z X)

omit [Fintype I] in
theorem diagonals_admissible (bx : Bounded x) (by' : Bounded y) (bz : Bounded z) :
    Admissible (diagonals x y z) :=
  (admissible_act bx).blocks (admissible_act by') (admissible_act bz)

theorem pull_diagonals (bx : Bounded x) (by' : Bounded y) (bz : Bounded z)
    (a b c : I → ℂ_[p]) (F : MvPowerSeries I ℂ_[p]) :
    (pull a b c F).subst (diagonals x y z) = rescale (a*x + b*y + c*z) F := by
  rw [diagonals,pull_blocks (admissible_act bx) (admissible_act by') (admissible_act bz),
    act_act,act_act,act_act,← act_add,← act_add,act_X,rescale_eq_subst]

theorem comparison_diagonals {V : MvPowerSeries (Triple I) ℂ_[p]}
    (h : P.Comparison V)
    (bx : Bounded x) (by' : Bounded y) (bz : Bounded z)
    (hx : SmoothAction P x) (hy : SmoothAction P y) (hz : SmoothAction P z) :
    (V.subst (diagonals x y z)).constantCoeff = 1 ∧
      V.subst (diagonals x y z) ∈ functions P.u P.zero := by
  have hb := diagonals_admissible bx by' bz
  refine ⟨(origin_subst _ hb.zero _).trans h.1,
    smooth_substitution hb.zero (A := triple P.u) (ha := triple_zero P.zero) ?_ h.2⟩
  intro i
  rw [triple,subst_comp_subst_apply (block_subst _) hb.has]
  have hsub (j : I) : (block (R := ℂ_[p]) i.1 j).subst (diagonals x y z) =
      diagonals x y z (i.1,j) := subst_X hb.has _
  simp_rw [hsub]
  by_cases h₀ : i.1 = 0
  · simpa only [diagonals,blocks,h₀,↓reduceIte,act_X,← rescale_eq_subst] using hx i.2
  by_cases h₁ : i.1 = 1
  · simpa only [diagonals,blocks,h₁,show (1 : Fin 3) ≠ 0 by decide,↓reduceIte,act_X,
      ← rescale_eq_subst] using hy i.2
  simpa only [diagonals,blocks,h₀,h₁,↓reduceIte,act_X,← rescale_eq_subst] using hz i.2

end Colmez.Local.Good
