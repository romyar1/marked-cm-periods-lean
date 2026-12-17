import ColmezArithmetic.BostExtract
import ColmezArithmetic.BostHost

/-!
# A bounded rank-one normalization pulled up from a fixed field
-/

noncomputable section
namespace Colmez.Vacuum

open New New.Space NumberField Real Finset
open scoped Classical Pointwise

variable {E F J : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    [Fintype J] {H : ℝ} {m : ℕ}

/-- A complex isometry, with explicitly rational arguments on the host
and an integer (m) clearing the period lattice. -/
structure PullSystem (E F J : Type) [Field E] [CMType E] [WeilData E]
    [Field F] [CMType F] [WeilData F] [Fintype J] (m : ℕ) where
  L : J → Coordinates E →L[ℂ] Coordinates F
  form : fockForm (InfinitePlace E × Unit) =
    ∑ j, RealComplexForm.pullForm (L j) (fockForm (InfinitePlace F × Unit))
  rational : ∀ j (x : Unit → E), ∃ y : Unit → F, L j (realImage x) = realImage y
  periods : ∀ j (x : Unit → E), x ∈ idealLattice E Unit →
    ∃ y ∈ idealLattice F Unit, L j (realImage ((m : E) • x)) = realImage y

namespace PullSystem

variable (D : PullSystem E F J m) (S : Host F H)

def product : Coordinates E → ℂ := ∏ j, S.G ∘ D.L j

theorem shift (x : Unit → E) :
    ratShift x (D.product S) =
      ∏ j, (fockForm (InfinitePlace F × Unit)).thetaShift (D.L j (realImage x)) S.G ∘ D.L j := by
  rw [ratShift,D.form,product,thetaShift_prod]

theorem theta : IsThetaFunction (star ((2*m : ℕ) : E) • idealLattice E Unit)
    (D.product S) := by
  refine ⟨?_,?_⟩
  · have he : D.product S = fun z => ∏ j, S.G (D.L j z) := by ext z; simp [product]
    rw [he]
    have ha := S.analytic
    fun_prop
  rintro - ⟨x,hx,rfl⟩
  change signedShift (star ((2*m : ℕ) : E) • x) (D.product S) = D.product S
  have hm : (m : E) • x ∈ idealLattice E Unit := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hx _
  rw [star_natCast,Nat.cast_mul,Nat.cast_ofNat,mul_smul,signedShift_apply,
    even_semichar hm,one_smul,D.shift]
  unfold product
  refine prod_congr rfl fun j _ => ?_
  obtain ⟨y,hy,he⟩ := D.periods j x hx
  rw [two_smul E,realImage_add,map_add,he,← realImage_add,← two_smul F]
  exact congrArg (fun f => f ∘ D.L j) (S.periods y hy)

theorem values (x : Unit → E) :
    ∃ y : J → Unit → F, ratShift x (D.product S) 0 = ∏ j, ratShift (y j) S.G 0 := by
  choose y hy using fun j => D.rational j x
  refine ⟨y,?_⟩
  rw [D.shift,Finset.prod_apply]
  exact prod_congr rfl fun j _ => by rw [hy,Function.comp_apply,map_zero]; rfl

theorem nonzero : D.product S 0 ≠ 0 := by
  simp only [product,Finset.prod_apply,Function.comp_apply,map_zero]
  exact prod_ne_zero_iff.mpr fun _ _ => S.nonzero

end PullSystem

end Colmez.Vacuum
