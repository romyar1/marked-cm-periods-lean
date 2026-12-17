import ColmezArithmetic.GoodBiform
import ColmezArithmetic.GoodChart

/-!
# Simultaneous Cartier integrality from the individual axes and smooth addition
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary SmoothChart Finset

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    (P : Parameters I T p) {x y : I → ℂ_[p]}

/-- Smoothness of the formal group addition law in the given parameters. -/
def SmoothAddition : Prop :=
  ∀ j, pull 1 1 0 (P.u j) ∈ P.cubeRing.ring

def OnDisc (x : I → ℂ_[p]) : Prop := Bounded x ∧ ∀ j, Integral (rescale x (P.u j))

variable {P}

theorem triple_disc (hx : OnDisc P x) (hy : OnDisc P y) :
    Admissible (fun i => (triple P.u i).subst (blocks (act x X) (act y X) (act x X))) := by
  let B := blocks (act x X) (act y X) (act x (X : I → MvPowerSeries I ℂ_[p]))
  have hb : Admissible B := (admissible_act hx.1).blocks (admissible_act hy.1) (admissible_act hx.1)
  refine ⟨fun i => (origin_subst _ hb.zero _).trans (triple_zero P.zero i),?_⟩
  intro i
  rw [triple,subst_comp_subst_apply (block_subst _) hb.has]
  have hsub (j : I) : (block (R := ℂ_[p]) i.1 j).subst B = B (i.1,j) := subst_X hb.has _
  simp_rw [hsub]
  by_cases h₀ : i.1 = 0
  · simpa only [B,blocks,h₀,↓reduceIte,act_X,← rescale_eq_subst] using hx.2 i.2
  by_cases h₁ : i.1 = 1
  · simpa only [B,blocks,h₁,show (1 : Fin 3) ≠ 0 by decide,↓reduceIte,act_X,← rescale_eq_subst] using hy.2 i.2
  simpa only [B,blocks,h₀,h₁,↓reduceIte,act_X,← rescale_eq_subst] using hx.2 i.2

theorem OnDisc.add (h : SmoothAddition P) (hx : OnDisc P x) (hy : OnDisc P y) :
    OnDisc P (x + y) := by
  refine ⟨fun i => (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hx.1 i) (hy.1 i)),fun j => ?_⟩
  have hb := (admissible_act hx.1).blocks (admissible_act hy.1) (admissible_act hx.1)
  obtain ⟨g,hg⟩ := (mem_iff _ (triple_zero P.zero)).mp (h j)
  have he := congrArg (fun G => subst (blocks (act x X) (act y X) (act x X)) G) hg
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (triple_zero P.zero)) hb.has,
    pull_blocks (admissible_act hx.1) (admissible_act hy.1) (admissible_act hx.1),
    act_one,act_one,act_zero,add_zero,← act_add, act_X (x + y),← rescale_eq_subst] at he
  rw [← he]
  refine integral_subst (triple_disc hx hy) ?_
  intro d
  simpa [seriesToCp] using mem_valRingCp.mp (coeff d g).property

theorem simultaneous [DecidableEq I] (h : SmoothAddition P) (t : I → ℂ_[p]) (ht : Bounded t)
    (hi : ∀ i j, Integral (rescale (Pi.single i (t i)) (P.u j))) :
    ∀ j, Integral (rescale t (P.u j)) := by
  have hk (S : Finset I) : OnDisc P (∑ i ∈ S, Pi.single i (t i)) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      refine ⟨fun _ => by simp,fun j d => ?_⟩
      rw [rescale_zero_apply,P.zero,map_zero,map_zero,norm_zero]; exact zero_le_one
    | @insert i S his ih =>
      rw [sum_insert his]
      refine OnDisc.add h ⟨?_,hi i⟩ ih
      intro j
      rw [Pi.single_apply]
      split
      · exact ht i
      · simp
  have he : ∑ i, Pi.single i (t i) = t := by
    funext j
    simp [Pi.single_apply]
  exact he ▸ (hk univ).2

end Colmez.Local.Good
