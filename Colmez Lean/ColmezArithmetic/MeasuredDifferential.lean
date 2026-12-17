import ColmezArithmetic.MeasuredValues

/-!
# The integral cotangent axis

The fractional denominator of the first differential also describes
the actual integral coordinate functionals on the Lie lattice.
In particular every nonzero element of that ideal gives a nonzero
representative in the dual of the Lie lattice.
-/
noncomputable section
open NumberField Module New.Colmez
open scoped Classical nonZeroDivisors
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG)

include hM hfg in
theorem integral_coordinate (i : ι) (z : L) :
    z ∈ (dualDenom τ φ M i : FractionalIdeal (𝓞 L)⁰ L) ↔
      ∃ ξ : Dual (𝓞 L) M, ∀ v, (ξ v : L) = z * v.val i := by
  rw [dual_eq τ φ hM hfg,FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a,ha,rfl⟩
    let f : M →ₗ[𝓞 L] L := a • ((LinearMap.proj i).comp M.subtype)
    let e := LinearEquiv.ofInjective (Algebra.linearMap (𝓞 L) L) RingOfIntegers.coe_injective
    have hf (v : M) : f v ∈ LinearMap.range (Algebra.linearMap (𝓞 L) L) := ha v.val v.property
    exact ⟨e.symm.toLinearMap.comp (f.codRestrict _ hf),fun v =>
      congrArg Subtype.val (e.apply_symm_apply ⟨f v,hf v⟩)⟩
  · rintro ⟨ξ,hξ⟩
    let v : M := ⟨Pi.single i 1,(hM.primitive i 1).mpr (Subring.one_mem _)⟩
    have he : (ξ v : L) = z := by
      rw [hξ]
      change z * (Pi.single i (1 : L) : ι → L) i = z
      rw [Pi.single_eq_same,mul_one]
    refine ⟨ξ v,fun w hw => ⟨ξ ⟨w,hw⟩,?_⟩,he⟩
    change (ξ ⟨w,hw⟩ : L) = (ξ v : L) * w i
    rw [hξ,he]

include hfg in
theorem cotangent_rescaled [IsGalois ℚ K] (i : ι) (x : Lˣ) (z : L) :
    z ∈ rescaled x (cotangentIdeal τ φ M hM i) ↔
      ∃ ξ : Dual (𝓞 L) M, ∀ v, (ξ v : L) = z * ((x : L) * v.val i) := by
  rw [cotangentIdeal_eq,mem_rescaled,integral_coordinate τ φ hM hfg]
  simp only [mul_assoc]

end Colmez.Measured
