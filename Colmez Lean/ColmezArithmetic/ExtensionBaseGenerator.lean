import ColmezArithmetic.ExtensionBaseLift
import ColmezArithmetic.StageBaseFrame

/-!
# Global cyclicity after a finite extension

When the projected ideals are principal, a generator can be chosen over a
finite extension by correcting its coordinates modulo the conductor.
-/
noncomputable section
open NumberField Module New.Colmez
open scoped Classical Pointwise
namespace Colmez.Generator

variable {E L T ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] [Algebra L T] (e : ι → E →ₐ[ℚ] L)
    (M : Submodule (𝓞 L) (ι → L)) [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1400000 in
theorem corrected {b : ι → L} (h : Projects M b)
    {c : 𝓞 L} (hc : ∀ i, Pi.single i c ∈ typeLattice (fun j => integralLabel (e j)))
    {m : ι → L} (hm : m ∈ M)
    {d : 𝓞 L} (hcop : IsCoprime d c) (hd : ∀ x ∈ M, d • x ∈ orbit (act e) m)
    {a : ι → 𝓞 L} (ha : ∀ i, m i = a i • b i)
    {u : ι → 𝓞 T} (hu : ∀ i, IsUnit (u i))
    (hr : ∀ i, algebraMap (𝓞 L) (𝓞 T) c ∣ algebraMap (𝓞 L) (𝓞 T) (a i) - u i)
    (N : Submodule (𝓞 T) (ι → T)) (hs : StableLie (label e T) N)
    (hN : N = Submodule.span (𝓞 T) ((fun y : ι → L => algebraMap L T ∘ y) '' (M : Set (ι → L)))) :
    GlobalCyclic (label e T) N := by
  let φ := algebraMap L T
  let f := algebraMap (𝓞 L) (𝓞 T)
  have lift (x) (hx : x ∈ M) : φ ∘ x ∈ N := by
    rw [hN]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  have mul (r : 𝓞 L) (z : L) : φ (r • z) = f r • φ z := by
    simp only [φ,f,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply]
  let w := φ ∘ m
  let v : ι → T := fun i => u i • φ (b i)
  let S := orbit (act (label e T)) v
  let z : ι → T := fun i => φ c * φ (b i)
  have hn (i) : Pi.single i (z i) ∈ N := by
    obtain ⟨x,hx,he⟩ := h.attain i
    have hh := orbit_le _ _ hs (lift x hx) (axis e (hc i) (φ ∘ x))
    rw [Function.comp_apply,he] at hh
    exact hh
  have ht (i) : Pi.single i (z i) ∈ S :=
    unit_axis e (hc i) (φ ∘ b) u (hu i)
  have diff (i) : ∃ r : 𝓞 T, (w - v) i = r • z i := by
    obtain ⟨r,he⟩ := hr i
    refine ⟨r,?_⟩
    change φ (m i) - u i • φ (b i) = r • (φ c * φ (b i))
    rw [ha,mul,← sub_smul,show f (a i) - u i = f c * r from he,mul_comm (f c),mul_smul]
    rfl
  have hv : v ∈ N := by
    have hh := N.sub_mem (lift m hm) (from_axes N z hn diff)
    exact (sub_sub_cancel w v) ▸ hh
  have hw : w ∈ S := by
    have hh := S.add_mem (from_axes S z ht diff) (self (label e T) v)
    rwa [sub_add_cancel] at hh
  refine ⟨v,hv,?_⟩
  change N ≤ S
  rw [hN]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  have hdx : f d • (φ ∘ x) ∈ S := by
    have hh : φ ∘ (d • x) ∈ S :=
      orbit_le _ _ (stable_orbit (label e T) v) hw (map_orbit e (hd x hx))
    rwa [show φ ∘ (d • x) = f d • (φ ∘ x) from funext fun i => mul d (x i)] at hh
  have hcx : f c • (φ ∘ x) ∈ S := by
    apply from_axes S z ht
    intro i
    obtain ⟨r,he⟩ := h.all x hx i
    refine ⟨f r,?_⟩
    change f c • φ (x i) = f r • (φ c * φ (b i))
    rw [he,mul,smul_comm]
    rfl
  obtain ⟨p,q,he⟩ := hcop.map f
  have hh := S.add_mem (S.smul_mem p hdx) (S.smul_mem q hcx)
  rwa [← mul_smul,← mul_smul,← add_smul,he,one_smul] at hh

end Colmez.Generator
