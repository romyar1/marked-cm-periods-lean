import ColmezArithmetic.SeparationIntegralSquare

/-!
# The trace-one comparison after doubling

The pairing is additive after multiplying by two. The adjoint action
therefore gives the required comparison after pullback by doubling.
The constant line at zero is retained, so the calculation holds even
when the original line has not yet been rigidified.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.Refinement
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [Ring O] [ModuleObj O A]
    {c : Pic A.left} {T : Over S} (x : T ⟶ A) (a b : O)

def gap (c : Pic A.left) (a : O) (x : T ⟶ A) :=
  c.atPoint (x + a • x) + (c.atPoint (0 : T ⟶ A) + c.atPoint (0 : T ⟶ A)) -
    ((c.atPoint x + c.atPoint x) + c.atPoint (a • x))

theorem twice_add (hc : c.ParallelogramLaw) (v w : T ⟶ A) :
    2 • c.pairing (v+w) x = 2 • c.pairing v x + 2 • c.pairing w x := by
  have hv := hc.pairing_add_add_pairing_sub v w x
  have hw := hc.pairing_add_add_pairing_sub w v x
  rw [add_comm w v] at hw
  have h₀ := hc.pairing_add_add_pairing_sub 0 (v-w) x
  have hz : c.pairing 0 x = 0 := by simp [Pic.pairing]
  rw [zero_add,zero_sub,neg_sub,hz,smul_zero] at h₀
  linear_combination (norm := module) hv + hw - h₀

theorem quadruple (hc : c.ParallelogramLaw) (ha : a+b = 1)
    (hr : c.pairing (a • x) x = c.pairing x (b • x)) :
    4 • gap c a x = 0 := by
  have h := twice_add x hc (a • x) (b • x)
  rw [← add_smul,ha,one_smul,← pairing_comm x (b • x),← hr,pairing_comm (a • x)] at h
  have hd := hc x x
  rw [sub_self] at hd
  unfold Pic.pairing at h
  unfold gap
  linear_combination (norm := module) -h + 2 • hd

set_option maxHeartbeats 750000 in
theorem gap_double (hc : c.ParallelogramLaw) (ha : a+b = 1)
    (hr : c.pairing (a • x) x = c.pairing x (b • x)) :
    gap c a (x+x) = 0 := by
  have hd (y : T ⟶ A) := hc y y
  have hx := hd x
  have hy := hd (a • x)
  have hz := hd (x + a • x)
  simp only [sub_self] at hx hy hz
  have h := quadruple x a b hc ha hr
  unfold gap at h ⊢
  rw [smul_add,add_add_add_comm x x (a • x) (a • x)]
  linear_combination (norm := module) h + hz - 2 • hx - hy

variable {I : Type} (L : LineBundle A.left I)

def ratio (L : LineBundle A.left I) (a : O) :=
  let L₀ := L.pull (0 : A ⟶ A).left
  ((L.pull (𝟙 A + a • 𝟙 A).left).mul (L₀.mul L₀)).mul
    (((L.mul L).mul (L.pull (a • 𝟙 A).left)).inv)

theorem ratio_class : (ratio L a).picClass = gap L.picClass a (𝟙 A) := by
  have hid : L.picClass.atPoint (𝟙 A) = L.picClass := by simp [Pic.atPoint]
  rw [gap,hid]
  rfl

theorem ratio_at : (ratio L a).picClass.pull x.left = gap L.picClass a x := by
  rw [ratio_class]
  simp only [gap,Pic.atPoint,map_add,map_sub,← Pic.pull_comp,← Over.comp_left,
    comp_add,comp_zero,ModuleObj.comp_smul,Category.comp_id]

theorem ratio_origin :
    (ratio L a).picClass.pull (0 : 𝟙_ (Over S) ⟶ A).left = 0 := by
  rw [ratio_at]
  simp only [gap,smul_zero,add_zero]
  abel

theorem ratio_double (hc : L.picClass.ParallelogramLaw) (ha : a+b = 1)
    (hr : L.picClass.pairing (a • 𝟙 A) (𝟙 A) = L.picClass.pairing (𝟙 A) (b • 𝟙 A)) :
    (ratio L a).picClass.pull ((2 : ℕ) • 𝟙 A).left = 0 := by
  rw [ratio_at,two_smul]
  exact gap_double _ a b hc ha hr

end Colmez.Vacuum.Refinement
