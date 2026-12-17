import ColmezArithmetic.GoodSmoothPull

/-!
# Multiplication by positive integers from the smooth addition law
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Fixed

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {x y : I → ℂ_[p]}

/-- Smooth actions pull all functions in the local ring back to
the same ring. -/
def SmoothAction (P : Parameters I T p) (v : I → ℂ_[p]) : Prop :=
  ∀ i, rescale v (P.u i) ∈ functions P.u P.zero

theorem SmoothAction.add (h : SmoothAddition P)
    (hx : SmoothAction P x) (hy : SmoothAction P y) (bx : Bounded x) (by' : Bounded y) :
    SmoothAction P (x+y) := by
  let B := blocks (act x X) (act y X) (act x (X : I → MvPowerSeries I ℂ_[p]))
  have hb : Admissible B := (admissible_act bx).blocks (admissible_act by') (admissible_act bx)
  have hw : ∀ i, (triple P.u i).subst B ∈ functions P.u P.zero := by
    intro i
    rw [triple,subst_comp_subst_apply (block_subst _) hb.has]
    have hsub (j : I) : (block (R := ℂ_[p]) i.1 j).subst B = B (i.1,j) := subst_X hb.has _
    simp_rw [hsub]
    by_cases h₀ : i.1 = 0
    · simpa only [B,blocks,h₀,↓reduceIte,act_X,← rescale_eq_subst] using hx i.2
    by_cases h₁ : i.1 = 1
    · simpa only [B,blocks,h₁,show (1 : Fin 3) ≠ 0 by decide,↓reduceIte,act_X,
        ← rescale_eq_subst] using hy i.2
    simpa only [B,blocks,h₀,h₁,↓reduceIte,act_X,← rescale_eq_subst] using hx i.2
  intro j
  have hh := smooth_substitution hb.zero hw (ha := triple_zero P.zero) (h j)
  unfold B at hh
  rw [pull_blocks (admissible_act bx) (admissible_act by') (admissible_act bx),act_one,act_one,
    act_zero,add_zero,← act_add,act_X (x+y),← rescale_eq_subst] at hh
  exact hh

theorem SmoothAction.natural (h : SmoothAddition P) (n : ℕ) :
    SmoothAction P (fun _ => (n : ℂ_[p])) := by
  have ho : SmoothAction P 1 := by
    intro i
    rw [rescale_one]
    exact (mem_iff P.u P.zero).mpr ⟨X i,by
      simp [seriesToCp,subst_X (hasSubst_of_constantCoeff_zero P.zero)]⟩
  induction n with
  | zero =>
    intro i
    have hh : (fun _ : I => ((0 : ℕ) : ℂ_[p])) = 0 := by funext i; simp
    rw [hh,rescale_zero_apply,P.zero,map_zero]
    exact P.base.ring.zero_mem
  | succ n ih =>
    have hh : (fun _ : I => ((n + 1 : ℕ) : ℂ_[p])) = (fun _ => (n : ℂ_[p])) + 1 := by
      funext i
      simp
    rw [hh]
    exact ih.add h ho (fun _ => IsUltrametricDist.norm_natCast_le_one _ _) (fun _ => by simp)

end Colmez.Local.Good
