import ColmezArithmetic.MeasuredCyclic
import ColmezArithmetic.MeasuredPrimitive
import ColmezArithmetic.MeasuredRelations

/-!
# The integral quotient W at a marked embedding

Use the presentation of the specialization of the cotangent module:
impose ξ ∘ [a] = τ(a) ξ for every CM integer and every functional.
Evaluation at the primitive Lie vector identifies this quotient with
the integers, including at ramified primes. The kernel calculation
takes place before any removal of torsion.
-/
noncomputable section
open Module NumberField SharedLean.CM New.Colmez
open scoped Classical
namespace Colmez.Measured

variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} {e : ι → E →ₐ[ℚ] L}
    (hM : CyclicFrame e M) (i : ι)

def WRelations := relations (cotangentAction hM.stable) (integralLabel (e i))

abbrev W := Dual (𝓞 L) M ⧸ WRelations hM i

theorem evaluation_action (a : 𝓞 E) (ξ : Dual (𝓞 L) M) :
    evaluation hM i (cotangentAction hM.stable a ξ) =
      integralLabel (e i) a * evaluation hM i ξ := by
  let t := latticeAction (fun j => integralLabel (e j)) M hM.stable a
  have he : t (axisVector hM i) = integralLabel (e i) a • axisVector hM i := by
    refine Subtype.ext (funext fun j => ?_)
    change e j a * (Pi.single i (1 : L) : ι → L) j =
      e i a * (Pi.single i (1 : L) : ι → L) j
    by_cases hj : j = i
    · rw [hj]
    rw [Pi.single_eq_of_ne hj,mul_zero,mul_zero]
  change ξ (t (axisVector hM i)) = _ * ξ (axisVector hM i)
  rw [he,map_smul,smul_eq_mul]

variable (hfg : M.FG) (hH : IntegralHodge e M hM.stable)

include hfg hH in
theorem evaluation_kernel : LinearMap.ker (evaluation hM i) = WRelations hM i :=
  kernel_relations _ _ _ (evaluation_surjective hM i hfg) (evaluation_action hM i)
    (local_cotangent hM.stable hfg hH)

def quotientLine : W hM i ≃ₗ[𝓞 L] 𝓞 L :=
  (Submodule.quotEquivOfEq _ _ (evaluation_kernel hM i hfg hH).symm).trans
    ((evaluation hM i).quotKerEquivOfSurjective (evaluation_surjective hM i hfg))

theorem quotientLine_apply (ξ : Dual (𝓞 L) M) :
    quotientLine hM i hfg hH ((WRelations hM i).mkQ ξ) = ξ (axisVector hM i) := rfl

theorem quotientLine_coordinate (ξ : Dual (𝓞 L) M) (z : L)
    (hξ : ∀ v, (ξ v : L) = z * v.val i) :
    (quotientLine hM i hfg hH ((WRelations hM i).mkQ ξ) : L) = z := by
  rw [quotientLine_apply,hξ]
  change z * (Pi.single i (1 : L) : ι → L) i = z
  rw [Pi.single_eq_same,mul_one]

end Colmez.Measured
