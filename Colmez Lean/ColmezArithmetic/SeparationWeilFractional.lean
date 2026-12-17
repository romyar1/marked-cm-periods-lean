/-
The common-denominator construction adapts Axiom Math c578e9b1,
New/Derivatives/Vacuum/SignedThetaPushforward.lean, lines 191–214,
Apache-2.0. See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilFree
import Mathlib.RingTheory.PicardGroup

/-!
# The rank-one pushforward as a fractional ideal

One algebraic scale for the complex ratios bounds all denominators.
The integral sections then form a nonzero fractional ideal, hence an
invertible module. This argument uses an arbitrary number field and an
arbitrary embedding of it into the complex numbers.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical nonZeroDivisors
namespace Colmez.Vacuum.SectionLine
variable {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))}
    [IsAbelianScheme A] {I : Type} {M : LineBundle A.left I} {σ : L →+* ℂ}
    {s : M.H0 (𝓞 L)}

theorem linear_embedding (hs : s ≠ 0)
    (hp : ∀ t : M.H0 (𝓞 L), ∃ r : L, Proportional σ s t (σ r)) :
    ∃ f : M.H0 (𝓞 L) →ₗ[𝓞 L] L, Function.Injective f ∧
      ∀ t, Proportional σ s t (σ (f t)) := by
  obtain ⟨p,i,hi,hne⟩ := nonzero σ s hs
  choose g hg using hp
  let f : M.H0 (𝓞 L) →ₗ[𝓞 L] L :=
    { toFun := g
      map_add' := by
        intro t u
        apply σ.injective
        apply mul_right_cancel₀ hne
        rw [map_add,add_mul,← hg t p i hi,← hg u p i hi,← hg _ p i hi]
        rfl
      map_smul' := by
        intro a t
        apply σ.injective
        apply mul_right_cancel₀ hne
        change σ (g (a • t)) * _ = σ ((a : L) * g t) * _
        rw [map_mul,mul_assoc,← hg t p i hi,← hg _ p i hi,scalar σ] }
  refine ⟨f,?_,hg⟩
  intro t u he
  refine H0_ext fun {j} hr ht => (separating (A := A) σ).pointFn_ext hr ht ?_
  intro q hq
  rw [hg t q j hq,hg u q j hq,show g t = g u from he]

theorem invertible (hs : s ≠ 0)
    (hp : ∀ t : M.H0 (𝓞 L), ∃ r : L, Proportional σ s t (σ r))
    {v : ℂ} (hv : v ≠ 0) (hi : IsIntegral ℤ v)
    (integral : ∀ (t : M.H0 (𝓞 L)) (c : L), Proportional σ s t (σ c) →
      IsIntegral ℤ (σ c * v)) :
    Module.Invertible (𝓞 L) (M.H0 (𝓞 L)) := by
  obtain ⟨f,hf,hprop⟩ := linear_embedding hs hp
  obtain ⟨d,hd,hdv⟩ := hi.isAlgebraic.inv.exists_integral_multiple
  have denom (t : M.H0 (𝓞 L)) : IsIntegral ℤ ((d : L) * f t) := by
    let j : L →ₐ[ℤ] ℂ := σ.toIntAlgHom
    apply (isIntegral_algHom_iff j σ.injective).mp
    have h := hdv.mul (integral t _ (hprop t))
    rw [zsmul_eq_mul,mul_mul_mul_comm,inv_mul_cancel₀ hv,mul_one] at h
    rw [map_mul,map_intCast]
    exact h
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨LinearMap.range f, by
    refine ⟨(d : 𝓞 L),mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hd),?_⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨_,denom t⟩,by simp only [Algebra.smul_def,map_intCast]; rfl⟩⟩
  have hJ : J ≠ 0 := by
    intro hz
    have h : f s ∈ (0 : FractionalIdeal (𝓞 L)⁰ L) := hz ▸ (show f s ∈ J from ⟨s,rfl⟩)
    exact (map_ne_zero_iff f hf).mpr hs (by simpa using h)
  let U := Units.map (FractionalIdeal.coeSubmoduleHom (𝓞 L)⁰ L).toMonoidHom (Units.mk0 J hJ)
  let e : M.H0 (𝓞 L) ≃ₗ[𝓞 L] U.val := LinearEquiv.ofInjective f hf
  exact Module.Invertible.congr e.symm

end Colmez.Vacuum.SectionLine
