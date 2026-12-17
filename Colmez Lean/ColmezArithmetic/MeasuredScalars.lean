import ColmezArithmetic.MeasuredModels

/-!
# The two unscaled denominator modules in the whole field

Allow arbitrary field elements in the local tests. Primitivity forces
such an element to be integral if it passes every test. Thus neither
integral ideal lost any fractional multipliers by restricting its
definition to the integers.
-/
noncomputable section
open NumberField New.Colmez
open scoped Classical nonZeroDivisors
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)}

omit [NumberField L] in
theorem integral_of_local {z : L} (h : ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∃ s : 𝓞 L, s ∉ P ∧ (s : L) * z ∈ (algebraMap (𝓞 L) L).range) :
    z ∈ (algebraMap (𝓞 L) L).range := by
  let V := LinearMap.range (Algebra.linearMap (𝓞 L) L)
  have h1 : (1 : 𝓞 L) ∈ V.colon {z} := by
    apply mem_of_local
    intro P hp
    obtain ⟨s,hs,hm⟩ := h P hp
    exact ⟨s,hs,by rw [mul_one]; exact Submodule.mem_colon_singleton.mpr hm⟩
  have hz : z ∈ V := by simpa only [one_smul] using Submodule.mem_colon_singleton.mp h1
  exact hz

variable (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG)

include hM hfg in
theorem dual_fractional (i : ι) (z : L) :
    z ∈ (dualDenom τ φ M i : FractionalIdeal (𝓞 L)⁰ L) ↔
      ∀ P : Ideal (𝓞 L), P.IsMaximal → ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P,
        dualIntegralAt φ P (z • lifted τ F.m i) := by
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a,ha,rfl⟩ P hp F
    rw [dual_eq τ φ hM hfg] at ha
    exact (dual_local τ φ F hp.isPrime hM i a).mpr ⟨1,hp.isPrime.one_notMem,by rwa [one_mul]⟩
  · intro h
    have hi : z ∈ (algebraMap (𝓞 L) L).range := by
      apply integral_of_local
      intro P hp
      obtain ⟨F⟩ := local_frame hM hfg P hp
      obtain ⟨s,hs,ht⟩ := h P hp F
      let v : M := ⟨Pi.single i 1,(hM.primitive i 1).mpr (Subring.one_mem _)⟩
      obtain ⟨r,hr⟩ := orbit_covers τ φ F hM v
      have hm := ht r
      rw [LinearMap.smul_apply,smul_eq_mul,lifted_orbit τ φ F hM,hr] at hm
      change (s : L) * (z * ((F.s : L) * (Pi.single i (1 : L) : ι → L) i)) ∈ _ at hm
      rw [Pi.single_eq_same,mul_one,mul_comm z,← mul_assoc] at hm
      exact ⟨s * F.s,hp.isPrime.mul_notMem hs F.unit,hm⟩
    obtain ⟨a,rfl⟩ := hi
    exact ⟨a,Ideal.subset_span h,rfl⟩

variable [Fintype ι] [IsGalois ℚ K]

include hM hfg in
theorem opposite_fractional (hτ : Function.Injective τ) (i : ι) (z : L) :
    z ∈ (oppositeDenom τ φ M i : FractionalIdeal (𝓞 L)⁰ L) ↔
      ∀ P : Ideal (𝓞 L), P.IsMaximal → ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P,
        integralAt φ P (z • opposite τ F.m i) := by
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a,ha,rfl⟩ P hp F
    rw [opposite_eq τ φ hτ hM hfg] at ha
    exact (opposite_iff τ φ F hp.isPrime hτ hM hfg i a).mpr
      ⟨1,hp.isPrime.one_notMem,by rwa [one_mul]⟩
  · intro h
    have hi : z ∈ (algebraMap (𝓞 L) L).range := by
      apply integral_of_local
      intro P hp
      obtain ⟨F⟩ := local_frame hM hfg P hp
      have ht := h P hp F
      rw [opposite,← Pi.single_smul',smul_eq_mul,integral_axis_iff] at ht
      obtain ⟨s,hs,y,hy,he⟩ := ht
      rw [full_factor τ φ hτ hM hfg] at hy
      have hm := (show y ∈ differentialDenom M i from Ideal.mul_le_left hy) F.m F.mem
      rw [he,mul_assoc,mul_assoc,inv_mul_cancel₀ (F.nonzero hM i),mul_one] at hm
      exact ⟨s,hs,hm⟩
    obtain ⟨a,rfl⟩ := hi
    exact ⟨a,Ideal.subset_span h,rfl⟩

end Colmez.Measured
