import ColmezArithmetic.MeasuredRepresentatives

/-!
# The primitive Lie vector and the integral quotient coordinate

The integral axis is saturated by primitivity. Its inclusion therefore
splits over the integers of the model field. Evaluation on the unit
vector maps the full integral cotangent module onto those integers.
-/
noncomputable section
open Module NumberField SharedLean.CM New.Colmez
open scoped Classical
namespace Colmez.Measured

variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} {e : ι → E →ₐ[ℚ] L}
    (hM : CyclicFrame e M) (i : ι)

def axisVector : M := ⟨Pi.single i 1,(hM.primitive i 1).mpr (Subring.one_mem _)⟩

def evaluation : Dual (𝓞 L) M →ₗ[𝓞 L] 𝓞 L := Dual.eval (𝓞 L) M (axisVector hM i)

def axisInclusion : (𝓞 L) →ₗ[𝓞 L] M := (LinearMap.id (R := 𝓞 L)).smulRight (axisVector hM i)

theorem axisInclusion_apply (a : 𝓞 L) :
    (axisInclusion hM i a).val = Pi.single i (a : L) := by
  change a • (Pi.single i (1 : L) : ι → L) = _
  rw [← Pi.single_smul',Algebra.smul_def,mul_one]

theorem axisInclusion_injective : Function.Injective (axisInclusion hM i) := by
  intro a b h
  have he := congrArg Subtype.val h
  rw [axisInclusion_apply,axisInclusion_apply] at he
  have hi := congrFun he i
  rw [Pi.single_eq_same,Pi.single_eq_same] at hi
  exact RingOfIntegers.coe_injective hi

theorem axisInclusion_saturated :
    Module.IsTorsionFree (𝓞 L) (M ⧸ LinearMap.range (axisInclusion hM i)) := by
  let t : M →ₗ[𝓞 L] (ι → L) :=
    M.subtype - (LinearMap.single (R := 𝓞 L) (φ := fun _ => L) i).comp
      ((LinearMap.proj i).comp M.subtype)
  have he : LinearMap.range (axisInclusion hM i) = LinearMap.ker t := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      rw [LinearMap.mem_ker]
      change (axisInclusion hM i a).val - Pi.single i ((axisInclusion hM i a).val i) = 0
      rw [axisInclusion_apply,Pi.single_eq_same,sub_self]
    · intro v hv
      have h : v.val = Pi.single i (v.val i) :=
        sub_eq_zero.mp (show v.val - Pi.single i (v.val i) = 0 from LinearMap.mem_ker.mp hv)
      obtain ⟨a,ha⟩ := (hM.primitive i _).mp (h ▸ v.property)
      exact ⟨a,Subtype.ext (by rw [axisInclusion_apply]; exact (congrArg (Pi.single i) ha).trans h.symm)⟩
  rw [he]
  exact Function.Injective.moduleIsTorsionFree t.quotKerEquivRange
    t.quotKerEquivRange.injective (map_smul _)

theorem evaluation_surjective (hfg : M.FG) : Function.Surjective (evaluation hM i) := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  obtain ⟨g,hg⟩ := saturated_retraction (axisInclusion hM i) (axisInclusion_injective hM i)
    (axisInclusion_saturated hM i)
  intro a
  refine ⟨a • g,?_⟩
  have hu : g (axisVector hM i) = 1 := by
    have hh := hg 1
    change g ((1 : 𝓞 L) • axisVector hM i) = 1 at hh
    rwa [one_smul] at hh
  change a * g (axisVector hM i) = a
  rw [hu,mul_one]

end Colmez.Measured
