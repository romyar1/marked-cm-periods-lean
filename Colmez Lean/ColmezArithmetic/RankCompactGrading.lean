import ColmezArithmetic.RankGradedPoint
import Lib.Weil.Periods.Equivariant
import Lib.Weil.Periods.BesselIntegral

/-!
# Splitting off the last compact coordinate

The definite part can be given a separate last coordinate without
changing the Bessel subgroup, the character, or the quotient integral.
This allows the initial Riesz period to use the original row indices,
while every step of the geometric support argument uses the marked
decomposition.
-/
noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Measure Matrix
open scoped Classical
namespace Colmez.RankFilling

variable {E ι X T : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [DecidableEq X] [DecidableEq T] {ε : ι → ℤˣ} {V : Space E ι ε} {N : E} {n : ℕ}
    (Y : Grading V N T n) (f : X ⊕ Unit ≃ T)

def markedGrade [Fintype X] : Grading V N (X ⊕ Unit) n where
  indexEquiv := (Equiv.sumCongr f (Equiv.refl _)).trans Y.indexEquiv
  gram_eq := Y.gram_eq.trans (compact_gram Y.indexEquiv f N).symm
  N_ne_zero_and_star_eq := Y.N_ne_zero_and_star_eq
  genericConst := Y.genericConst

variable [Fintype X]

theorem marked_degree : (markedGrade Y f).gradeOf = Y.gradeOf := by
  funext i
  obtain ⟨i,rfl⟩ := Y.indexEquiv.surjective i
  cases i <;> simp [gradeOf, markedGrade]

theorem marked_group : (markedGrade Y f).besselGroup = Y.besselGroup := by
  have h (i : ι) : ((markedGrade Y f).indexEquiv.symm i).isRight =
      (Y.indexEquiv.symm i).isRight := by
    obtain ⟨j,rfl⟩ := Y.indexEquiv.surjective i
    cases j <;> simp [markedGrade]
  ext g
  simp only [mem_besselGroup, marked_degree, h]

theorem marked_shift : (markedGrade Y f).shift = Y.shift := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := Y.indexEquiv.surjective i
  obtain ⟨j,rfl⟩ := Y.indexEquiv.surjective j
  cases i <;> cases j <;> simp [shift, gradedBlocks, markedGrade]

def markedBessel : (markedGrade Y f).besselGroup →* Y.besselGroup :=
  Subgroup.inclusion (marked_group Y f).le

theorem marked_equivariant [WeilData E] {W : Y.besselGroup → ℂ} (hw : Y.IsEquivariant W) :
    (markedGrade Y f).IsEquivariant (fun r ↦ W (markedBessel Y f r)) := by
  refine ⟨hw.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val),
    fun γ hγ r ↦ hw.rat_mul (markedBessel Y f γ) hγ (markedBessel Y f r), ?_⟩
  intro u hu r
  rw [marked_degree] at hu
  have h := hw.unipotent_mul (markedBessel Y f u) hu (markedBessel Y f r)
  rw [unipotentChar, marked_shift]
  exact h

private theorem integral_inclusion {H K : Subgroup (G E ε)}
    [LocallyCompactSpace H] [LocallyCompactSpace K] (h : H = K)
    (F : K → ℂ) (Γ : Subgroup (G E ε)) :
    ∫ r : H, F (Subgroup.inclusion h.le r) ∂((Γ ⊓ H).subgroupOf H).quotMeasure haar =
      ∫ r : K, F r ∂((Γ ⊓ K).subgroupOf K).quotMeasure haar := by
  subst K
  rfl

theorem marked_integral (F : Y.besselGroup → ℂ) :
    ∫ r : (markedGrade Y f).besselGroup, F (markedBessel Y f r) ∂(markedGrade Y f).besselMeasure =
      ∫ r : Y.besselGroup, F r ∂Y.besselMeasure :=
  integral_inclusion (marked_group Y f) F V.Γ

end Colmez.RankFilling
