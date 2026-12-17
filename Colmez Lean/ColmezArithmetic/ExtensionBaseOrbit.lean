import ColmezArithmetic.ExtensionBasePatch
import ColmezArithmetic.CMModel

/-!
# A simultaneous denominator for the coordinate projectors

One nonzero integer c times every coordinate projector belongs to the
CM order. The same integer works after arbitrary scalar extension.
-/
noncomputable section
open NumberField Module New.Colmez
open scoped Classical Pointwise
namespace Colmez.Generator
variable {E L T ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] (e : ι → E →ₐ[ℚ] L)
    (M : Submodule (𝓞 L) (ι → L))

def act (a : 𝓞 E) : End (𝓞 L) (ι → L) := LinearMap.mulLeft (𝓞 L) (fun i => e i a)

theorem self (v : ι → L) : v ∈ orbit (act e) v := by
  refine Submodule.subset_span ⟨1,?_⟩
  exact funext fun i => by change e i 1 * v i = v i; rw [map_one,one_mul]

theorem stable_orbit (v : ι → L) : StableLie e (orbit (act e) v) := by
  intro a x hx
  change act e a x ∈ orbit (act e) v
  refine Submodule.span_induction (p := fun y _ => act e a y ∈ orbit (act e) v)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b,rfl⟩
    refine Submodule.subset_span ⟨a*b,funext fun i => ?_⟩
    change e i ((a : E) * b) * v i = e i a * (e i b * v i)
    rw [map_mul,mul_assoc]
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    rw [map_smul]
    exact Submodule.smul_mem _ r hy

theorem orbit_le (h : StableLie e M) {v : ι → L} (hv : v ∈ M) :
    orbit (act e) v ≤ M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  exact h a v hv

theorem coordinate {v x : ι → L} (hx : x ∈ orbit (act e) v) (i : ι) :
    ∃ r : 𝓞 L, x i = r • v i := by
  obtain ⟨r,_,he⟩ := exists_mulK_of_mem_span (fun j => integralLabel (e j))
    (m := v) hx
  exact ⟨r i,congrFun he i⟩

theorem conductor [Fintype ι] [DecidableEq ι] (hi : Function.Injective e) :
    ∃ c : 𝓞 L, c ≠ 0 ∧ ∀ i, Pi.single i c ∈ typeLattice (fun j => integralLabel (e j)) := by
  let τ := fun j => integralLabel (e j)
  have ht : Function.Injective τ := integralLabel_injective.comp hi
  have hn (i) : eigenProd τ i ≠ ⊥ := eigenProd_ne_bot ht i
  choose r hr hr0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hn i)
  refine ⟨∏ i, r i,Finset.prod_ne_zero_iff.mpr fun i _ => hr0 i,fun i => ?_⟩
  apply (single_mem_typeLattice_iff τ ht (local_integral_labels e) i _).mpr
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) (hr i)

variable [Algebra L T]

abbrev label (T : Type) [Field T] [NumberField T] [Algebra L T] (i : ι) : E →ₐ[ℚ] T :=
  (algebraMap L T).toRatAlgHom.comp (e i)

theorem map_orbit {v x : ι → L} (hx : x ∈ orbit (act e) v) :
    algebraMap L T ∘ x ∈ orbit (act (label e T)) (algebraMap L T ∘ v) := by
  let S := orbit (act (label e T)) (algebraMap L T ∘ v)
  refine Submodule.span_induction (p := fun y _ => algebraMap L T ∘ y ∈ S) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨a,funext fun i => (map_mul (algebraMap L T) (e i a) (v i)).symm⟩
  · simp
  · intro y z _ _ hy hz
    exact (show algebraMap L T ∘ y + algebraMap L T ∘ z = algebraMap L T ∘ (y + z)
      from funext fun _ => (map_add _ _ _).symm) ▸ S.add_mem hy hz
  · intro r y _ hy
    have ht : algebraMap L T ∘ (r • y) =
        algebraMap (𝓞 L) (𝓞 T) r • (algebraMap L T ∘ y) := by
      funext i
      simp only [Function.comp_apply,Pi.smul_apply,Algebra.smul_def,map_mul,
        ← IsScalarTower.algebraMap_apply]
    rw [ht]
    exact S.smul_mem _ hy

theorem axis [DecidableEq ι] {c : 𝓞 L} {i : ι}
    (hc : Pi.single i c ∈ typeLattice (fun j => integralLabel (e j))) (v : ι → T) :
    Pi.single i (algebraMap L T c * v i) ∈ orbit (act (label e T)) v := by
  have ht : (fun j => algebraMap (𝓞 L) (𝓞 T) ((Pi.single i c : ι → 𝓞 L) j)) ∈
      typeLattice (fun j => integralLabel (label e T j)) := by
    let f := algebraMap (𝓞 L) (𝓞 T)
    let S := typeLattice (fun j => integralLabel (label e T j))
    refine Submodule.span_induction (p := fun x _ => f ∘ x ∈ S) ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨a,rfl⟩
      exact conjVec_mem_typeLattice _ a
    · simp
    · intro y z _ _ hy hz
      rw [show f ∘ (y + z) = f ∘ y + f ∘ z from funext fun _ => map_add _ _ _]
      exact S.add_mem hy hz
    · intro r y _ hy
      rw [show f ∘ (r • y) = f r • (f ∘ y) from funext fun _ => map_mul _ _ _]
      exact S.smul_mem _ hy
  have h := mulK_mem (fun j => integralLabel (label e T j)) _ (stable_orbit (label e T) v)
    ht (self (label e T) v)
  convert h using 1
  ext j
  by_cases he : j = i
  · subst j
    simp only [Pi.single_eq_same,mulK_apply,← IsScalarTower.algebraMap_apply]
  · simp [Pi.single_eq_of_ne he,mulK]

end Colmez.Generator
