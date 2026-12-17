import ColmezArithmetic.RayEntire
import New.Reduction.Zeros.PrimeError

/-!
# The logarithmic derivative in the ideal-series normalization

Both descriptions group the prime-power terms by the absolute norm.
-/
noncomputable section
open NumberField DedekindZetaZeroFree
open scoped Classical
namespace Colmez.Ray
variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

theorem ideal_series (hm : m ≠ ⊥) (ψ : RayClassCharacter F m) (hψ : ¬ψ.IsPrincipal) :
    IdealSeries (asIdeal ψ) (New.entireRayHeckeL F ψ) := by
  have hL := entire_spec hm ψ
  have hχ := New.norm_rayClassChar_le_one F hm ψ
  refine ⟨hL.1,fun _ => entire_ne hm ψ,hχ,entire_values hm ψ hψ,?_⟩
  intro z hz
  have h := New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay hχ hL hz
  rw [ite_eq_right hψ,zero_div,zero_sub] at h
  exact h

end Colmez.Ray
