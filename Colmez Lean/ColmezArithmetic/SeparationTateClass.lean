import ColmezArithmetic.SeparationIdele
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Polarized bottom ideals in a given ideal class

A ratio of two ideals in the same class is principal. Comparing
their polarized generators leaves a unit fixed by conjugation.
These units form a finitely generated group by Dirichlet's theorem.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Pointwise nonZeroDivisors
namespace Colmez.Vacuum

structure BottomFactor (F : Type) [Field F] [CMType F] where
  b : (Ideal (𝓞 F))⁰
  t : 𝓞 F
  ne : t ≠ 0
  real : star t = t
  congruent : ∃ d : 𝓞 F, t - 1 = 4 * d
  polarized : b.val * ((conjugation F).val • b.val) = Ideal.span {t}

namespace BottomFactor
variable (F : Type) [Field F] [CMType F]

def realUnits : Subgroup (𝓞 F)ˣ where
  carrier := {u | star u.val = u.val}
  one_mem' := star_one _
  mul_mem' {a b} ha hb := by
    change star (a.val * b.val) = a.val * b.val
    rw [star_mul',show star a.val = a.val from ha,show star b.val = b.val from hb]
  inv_mem' {a} ha := by
    change star a⁻¹.val = a⁻¹.val
    apply a.isUnit.mul_right_inj.mp
    rw [← show star a.val = a.val from ha,← star_mul',Units.mul_inv,star_one,
      show star a.val = a.val from ha,Units.mul_inv]

instance realUnits_fg : Group.FG (realUnits F) := by
  rw [Group.fg_iff_subgroup_fg,Subgroup.fg_iff_add_fg]
  exact (Submodule.fg_iff_addSubgroup_fg (realUnits F).toAddSubgroup.toIntSubmodule).mp
    (IsNoetherian.noetherian _)

variable {F}

theorem class_relation (x y : BottomFactor F) (h : ClassGroup.mk0 x.b = ClassGroup.mk0 y.b) :
    ∃ (r : F) (_ : r ≠ 0) (u : realUnits F),
      (y.t : F) = r * star r * (u.val.val : F) * x.t := by
  obtain ⟨a,b,ha,hb,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hs : Ideal.span {a * star a * x.t} = Ideal.span {b * star b * y.t} := by
    have hc := congrArg (fun I : Ideal (𝓞 F) => (conjugation F).val • I) he
    simp only [smul_mul',Ideal.smul_closure,Set.smul_set_singleton] at hc
    change Ideal.span {star a} * _ = Ideal.span {star b} * _ at hc
    simp only [← Ideal.span_singleton_mul_span_singleton,← x.polarized,← y.polarized]
    calc
      _ = (Ideal.span {a} * x.b.val) * (Ideal.span {star a} *
          ((conjugation F).val • x.b.val)) := by ac_rfl
      _ = _ := by rw [he,hc]; ac_rfl
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hs
  have hu' : star u.val = u.val := by
    have hh := congrArg star hu
    simp only [star_mul',star_star,x.real,y.real] at hh
    rw [mul_comm (star a),mul_comm (star b),← hu] at hh
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha (star_ne_zero.mpr ha)) x.ne) hh
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  refine ⟨(a : F) / b, div_ne_zero ha' hb', ⟨u,hu'⟩, ?_⟩
  have hf : (a : F) * star (a : F) * x.t * u.val = (b : F) * star (b : F) * y.t :=
    congrArg (fun z : 𝓞 F => (z : F)) hu
  change (y.t : F) = (a : F) / b * star ((a : F) / b) * u.val * x.t
  rw [star_div₀]
  have hb'' : star (b : F) ≠ 0 := star_ne_zero.mpr hb'
  field_simp
  linear_combination -hf

end BottomFactor
end Colmez.Vacuum
