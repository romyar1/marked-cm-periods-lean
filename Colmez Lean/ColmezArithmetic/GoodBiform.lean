import ColmezArithmetic.GoodLaws
import ColmezArithmetic.GoodRescale

/-!
# The diagonal scalar comparisons used at ramified primes
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Ordinary

variable {K I : Type} [NormedField K] [IsUltrametricDist K] [Fintype I]
    {F : MvPowerSeries I K} {x y z : I → K}

omit [Fintype I] [IsUltrametricDist K] in
theorem act_add (x y : I → K) (Z : I → MvPowerSeries I K) :
    act (x + y) Z = act x Z + act y Z := by
  funext i; simp [act,add_mul]

omit [Fintype I] [IsUltrametricDist K] in
theorem act_act (x y : I → K) (Z : I → MvPowerSeries I K) :
    act x (act y Z) = act (x * y) Z := by
  funext i; simp [act,mul_assoc]

omit [Fintype I] [IsUltrametricDist K] in
theorem act_X (x : I → K) :
    act x (X : I → MvPowerSeries I K) = x • X := by
  funext i; simp [act,MvPowerSeries.smul_eq_C_mul]

omit [Fintype I] in
theorem admissible_act (hx : Bounded x) : Admissible (act x (X : I → MvPowerSeries I K)) := by
  classical
  refine ⟨fun i => by simp [act],fun i => ?_⟩
  refine (Integral.constant (hx i)).mul ?_
  intro d; rw [coeff_X]; split <;> simp

omit [Fintype I] [IsUltrametricDist K] in
theorem difference_act (F : MvPowerSeries I K) (x y : I → K) :
    difference F (act x X) (act y X) = biform F x y := by
  rw [difference,← act_add,act_X,act_X,act_X,biform,
    rescale_eq_subst,rescale_eq_subst,rescale_eq_subst]

theorem cube_diagonal (hf : F.constantCoeff = 1) (hc : Cubical F) : Fixed.Cube F := by
  intro x y z hx hy hz
  have he := hc.add hf (admissible_act hx) (admissible_act hy) (admissible_act hz)
  rwa [← act_add,difference_act,difference_act,difference_act] at he

theorem adjoint_diagonal (hf : F.constantCoeff = 1) {a b : I → K} (h : Adjoint F a b)
    (hx : Bounded x) (hy : Bounded y) :
    Equivalent (biform F (a * x) y) (biform F x (b * y)) := by
  have he := h.compare hf (admissible_act hx) (admissible_act hy)
  rwa [act_act,act_act,difference_act,difference_act] at he

end Colmez.Local.Good
