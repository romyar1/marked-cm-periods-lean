import ColmezArithmetic.RayAnalytic
import Lib.Analytic.HeckeHalfPlane

/-!
# Entire ray L-functions for the induced lines

We use the entire function specified by Axiom Math and the zero-free
half-plane from DedekindZetaZeroFree. The possible principal pole
factor disappears for a nonprincipal ray character.
-/
noncomputable section
open NumberField DedekindZetaZeroFree
open scoped Classical
namespace Colmez.Ray
variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (ψ : RayClassCharacter F m)
include hm

theorem entire_spec : New.IsEntireRayHeckeL F ψ (New.entireRayHeckeL F ψ) := by
  obtain ⟨L,hL,_⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt F hm ψ
  rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  exact hL

theorem entire_ne {z : ℂ} (hz : 1 ≤ z.re) : New.entireRayHeckeL F ψ z ≠ 0 :=
  New.entireRayHeckeL_ne_zero_of_re_gt F hm ψ (by linarith)

theorem entire_values (hψ : ¬ψ.IsPrincipal) (x : ℝ) (hx : 1 < x) :
    New.entireRayHeckeL F ψ x =
      ∑' I : Ideal (𝓞 F), asIdeal ψ I * (I.absNorm : ℂ) ^ (-(x : ℂ)) := by
  rw [(entire_spec hm ψ).2 x (by simpa),ite_eq_right hψ,one_mul]
  rfl

end Colmez.Ray
