import ColmezArithmetic.GoodDistribution
import ColmezArithmetic.GoodLine
import Colmez.MatrixCongruence

/-!
# Diagonal comparison via the full product of independent pair restrictions
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed MatrixCongruence Finset

variable {K I σ : Type} [NormedField K] [IsUltrametricDist K] [Fintype I] [DecidableEq I]
    {F : MvPowerSeries I K} {Z : I → MvPowerSeries σ K}

theorem split_diagonal (hf : F.constantCoeff = 1) (hc : Cubical F) (hs : SquareLaw F)
    (hz : Admissible Z) :
    Equivalent (F.subst Z ^ 2)
      (∏ j : I × I, difference F (point j.1 (Z j.1)) (point j.2 (Z j.2))) := by
  classical
  have hp (i : I) : Admissible (point i (Z i)) := admissible_point i (hz.zero _) (hz.integral _)
  have he := hc.sum hf hp hz univ
  rw [sum_points] at he
  refine ((hs.compare hf hz).symm.trans he).trans ?_
  rw [Fintype.prod_prod_type]
  apply equiv_prod
  intro i
  have hi := hc.sum_right hf hp (hp i) univ
  rw [sum_points] at hi
  exact hi

variable {p : ℕ} [Fact p.Prime] {U : MvPowerSeries I ℂ_[p]}
    {W : I → MvPowerSeries σ ℂ_[p]} [Finite σ]

theorem diagonal_jets (hf : U.constantCoeff = 1) (hc : Cubical U) (hs : SquareLaw U)
    (hz : Admissible W) (H : ℕ) :
    Compared (integralJets σ (valRingCp p) H) (jet H (U.subst W) ^ 2)
      (∏ j : I × I, jet H ((restriction U j.1 j.2).subst
        (fun b : Bool => if b then W j.2 else W j.1))) := by
  obtain ⟨V,_,hV,he⟩ := split_diagonal hf hc hs hz
  refine ⟨jet H V,jet_mem_iff.mpr (fun d _ => mem_valRingCp.mpr (hV d)),?_⟩
  rw [← map_pow,he,map_mul,map_prod]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [restriction_subst hf _ _ (by intro b; cases b; exact hz.zero _; exact hz.zero _)]
  rfl

end Colmez.Local.Good
