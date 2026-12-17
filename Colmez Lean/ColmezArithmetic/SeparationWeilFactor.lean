import ColmezArithmetic.SeparationSignAppell

/-!
# The analytic factor at a pair of division points

The two evaluations of the Poincaré line, at (Nx,y) and at (x,Ny),
have the same multiplier on the period cover. At N-division points
the quotient of their local frames is the inverse Riemann phase.
-/
noncomputable section
open New New.Variety New.RealComplexForm CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical Real
namespace Colmez.Vacuum.WeilComparison
variable {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    (B : RealComplexForm V) (χ : V → ℂ) (N : ℕ) (l m x y : V)

def automorphy := χ l * Complex.exp (B l x + B l l / 2)

def cross :=
  Complex.exp ((π : ℂ) * Complex.I * B.riemannForm m l) *
    Complex.exp (B l y + B m x + (B l m + B m l) / 2)

theorem cross_nsmul :
    cross B (N • l) m (N • x) y = cross B l (N • m) x (N • y) := by
  simp only [cross,map_nsmul,_root_.smul_apply,LinearMap.smul_apply]

variable {B χ l m} (hB : IsAppellHumbert (L := Λ) B χ)

include hB in
theorem factor_add (hl : l ∈ Λ) (hm : m ∈ Λ) :
    automorphy B χ (l+m) (x+y) = automorphy B χ l x * automorphy B χ m y * cross B l m x y := by
  have he : B (l+m) (x+y) + B (l+m) (l+m) / 2 =
      (B l x + B l l / 2) + (B m y + B m m / 2) + (B l y + B m x + (B l m + B m l) / 2) := by
    simp only [map_add,_root_.add_apply]
    ring
  unfold automorphy cross
  rw [hB.semicharacter l hl m hm,he,Complex.exp_add,Complex.exp_add]
  ring

include hB in
theorem factor_nsmul (hl : l ∈ Λ) (hm : m ∈ Λ) :
    automorphy B χ (l + N • m) (x + N • y) * automorphy B χ (N • l) (N • x) * automorphy B χ m y =
    automorphy B χ (N • l + m) (N • x + y) * automorphy B χ l x * automorphy B χ (N • m) (N • y) := by
  rw [factor_add _ _ hB hl (nsmul_mem hm N),factor_add _ _ hB (nsmul_mem hl N) hm,cross_nsmul]
  ring

include hB in
theorem factor_ne (hl : l ∈ Λ) : automorphy B χ l x ≠ 0 :=
  mul_ne_zero (hB.ne_zero hl) (Complex.exp_ne_zero _)

include hB in
theorem phase_exp :
    B.riemannPhase (N • x) y = Complex.exp (B (N • x) y - B (N • y) x) := by
  rw [riemannPhase,coe_fourierChar_eq_exp]
  congr 1
  rw [← hB.sub_eq_riemannForm (N • x) y]
  simp only [map_nsmul,_root_.smul_apply]

include hB in
theorem ratio_cancel (hl : N • x ∈ Λ) (hm : N • y ∈ Λ)
    {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (automorphy B χ (N • y) x * a * (automorphy B χ (N • x) 0 * c) * b) *
      (automorphy B χ (N • x) y * b * a * (automorphy B χ (N • y) 0 * c))⁻¹ =
        (B.riemannPhase (N • x) y)⁻¹ := by
  have hx := hB.ne_zero hl
  have hy := hB.ne_zero hm
  rw [phase_exp _ _ _ hB,Complex.exp_sub]
  simp only [automorphy,map_zero,zero_add,Complex.exp_add]
  field_simp

end Colmez.Vacuum.WeilComparison
