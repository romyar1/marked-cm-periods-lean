import ColmezArithmetic.LocalDeterminant

/-!
# Geometric input to the local matrix estimate

A normalized frame has a cellwise diagonal comparison with the exit
factors. A translated section is a finite integral linear combination of
products of cells compared with this frame. Integrality of the product
is proved from these data, without assuming a unit constant term for
the translated sections.
-/

noncomputable section
namespace Colmez.Local

open New Finset Fintype MvPowerSeries MatrixCongruence

variable {I n m : Type} [Fintype I] [DecidableEq I] [Fintype n] [Fintype m] [DecidableEq m]
    {p : ℕ} [Fact p.Prime] {H : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq m] in
theorem coordinates_integral (u : Lists I n m (valRingCp p)) (i : I) (c : m × n) (H : ℕ) :
    IntegralThrough (valRingCp p) H (coordinates u i c) := by
  intro d _
  rw [coordinates, linearDirections, coeff_map]
  exact Subtype.property _

omit [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq m] in
theorem coordinates_zero (u : Lists I n m (valRingCp p)) (i : I) (c : m × n) :
    constantCoeff (coordinates u i c) = 0 := by
  simp [coordinates, linearDirections]

omit [Fintype n] in
/-- The frame uses precisely the same Lie coordinates as the chain rule. -/
theorem scaled_substitution (u : Lists I n m (valRingCp p)) (t : I → ℂ_[p])
    (i : I) (d : m) (x : n) :
    linearSeries (substitution (scaled t u) (i, d, x)) = t i • coordinates u i (d, x) := by
  simp [linearSeries, substitution, scaled, coordinates, linearDirections, vector,
    Fintype.sum_prod_type, ite_smul, Finset.smul_sum, MvPowerSeries.smul_eq_C_mul, mul_assoc]

/-- Data of the normalized frame after substituting the unscaled
directions. Only finitely many factors enter the jet comparison. -/
structure Frame (P : ExitPlan I) (H : ℕ) (u : Lists I n m (valRingCp p)) where
  half : valRingCp p
  two_mul_half : 2 * (half : ℂ_[p]) = 1
  count : ℕ
  place : Fin count → I
  height : Fin count → ℕ
  exit_mem : ∀ e, height e ∈ P.exits (place e)
  factor : Fin count → Factor (Variables I m) (valRingCp p) H p
  U : m × n → MvPowerSeries (Variables I m) ℂ_[p]
  normalized : ∀ c, constantCoeff (U c) = 1
  diagonal : ∀ c, Compared (integralJets (Variables I m) (valRingCp p) H)
    (MatrixCongruence.jet H (U c) ^ 2)
    (∏ e, (factor e).value (MatrixCongruence.jet H (cellTerm p (height e)
      (coordinates u (place e) c) (coordinates u (P.target (place e) (height e)) c))))

namespace Frame

variable {P : ExitPlan I} {u : Lists I n m (valRingCp p)} (D : Frame P H u)

/-- Factorization of the pullback of a translated section. -/
def Translated (f : MvPowerSeries (Variables I m) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries (Variables I m) ℂ_[p])
    (w : Fin k → valRingCp p), f = ∑ j, C (w j : ℂ_[p]) * ∏ c, V j c ∧
    ∀ j c, Compared (integralJets (Variables I m) (valRingCp p) H)
      (MatrixCongruence.jet H (V j c)) (MatrixCongruence.jet H (D.U c))

omit [DecidableEq I] [DecidableEq m] in
theorem integral (hu : P.Orthogonal p u) :
    IntegralThrough (valRingCp p) H (∏ c, D.U c) :=
  matrix_congruence D.half.property D.two_mul_half D.U D.factor D.height
    (fun e => coordinates u (D.place e))
    (fun e => coordinates u (P.target (D.place e) (D.height e)))
    D.normalized D.diagonal (fun _ c => coordinates_integral u _ c H)
    (fun _ c => coordinates_integral u _ c H) (fun _ => coordinates_zero u _)
    (fun e => hu.gamma H _ _ (D.exit_mem e))

omit [DecidableEq I] [DecidableEq m] in
theorem integral_translated (hu : P.Orthogonal p u)
    {f : MvPowerSeries (Variables I m) ℂ_[p]} (hf : D.Translated f) :
    IntegralThrough (valRingCp p) H f := by
  obtain ⟨k, V, w, rfl, hV⟩ := hf
  exact translated_sections (D.integral hu) V (fun j => (w j : ℂ_[p]))
    (fun j => (w j).property) hV

end Frame
end Colmez.Local
