import ColmezArithmetic.IntegralIsogeny
import ColmezArithmetic.UniformPair

/-!
# The identity comparison for two sets of periods of one CM scheme

The tangent chart and the primitive integral lattice coincide. The
two period systems may be in different coordinates. All the
prime-to-p factorizations are supplied by the identity.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} (A : Over (Spec (of (𝓞 L)))) [AddObj A] [ModuleObj (𝓞 E) A]

def IntegralIsogeny.identity : IntegralIsogeny E A A where
  f := 𝟙 A
  linear := fun _ => by simp
  degree := 1
  degree_ne := one_ne_zero
  kernel := by
    intro σ
    have h : (compHom (𝟙 A) (T := Over.mk (complexBase σ))).ker = ⊥ := by
      ext x
      rw [AddMonoidHom.mem_ker,AddSubgroup.mem_bot]
      change x ≫ 𝟙 A = 0 ↔ x = 0
      rw [Category.comp_id]
    rw [h]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  factor := by
    intro p hp
    have hn : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
    refine ⟨1,1,1,1,1,𝟙 A,𝟙 A,inferInstance,inferInstance,fun _ => by simp,
      fun _ => by simp,one_ne_zero,hn,hn,hn,hn,?_,?_,?_⟩ <;> simp

end Colmez
