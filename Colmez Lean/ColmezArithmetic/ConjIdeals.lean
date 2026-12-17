/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePeriodIdeal.lean, lines 12–91, and
MarkedConjugateWeilChart.lean, lines 13–49,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Derivatives.Vacuum.MarkedCMConjugation
import Lib.Adelic.Adeles.LocalFactors

/-!
# The fractional ideal of an arbitrary full CM period lattice
-/

noncomputable section
namespace Colmez.Vacuum

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
open scoped Classical nonZeroDivisors

/-- For a diagonal CM action in the full rational degree, the orbit of any
nonzero period spans the rational lattice. In particular the entire integral
period lattice is a diagonal multiple of a single fractional ideal. -/
theorem exists_fractionalIdeal_of_stable_periods {E I : Type} [Field E] [NumberField E]
    [Fintype I] [Nonempty I] (χ : I → E →+* ℂ)
    (Λ : Submodule ℤ (I → ℂ)) [IsFullRankLattice Λ]
    (dim : Module.finrank ℚ E = Module.finrank ℝ (I → ℂ))
    (stable : ∀ (a : 𝓞 E) v, v ∈ Λ → (fun j ↦ χ j a * v j) ∈ Λ) :
    ∃ (v : I → ℂ) (J : FractionalIdeal (𝓞 E)⁰ E), (∀ i, v i ≠ 0) ∧ 1 ∈ J ∧
      ∀ z, z ∈ Λ ↔ ∃ a ∈ J, z = fun j ↦ χ j a * v j := by
  classical
  have hit (i : I) : ∃ v ∈ Λ, v i ≠ 0 := by
    by_contra! H
    let π : (I → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj i
    have incl : Submodule.span ℝ (Λ : Set (I → ℂ)) ≤ LinearMap.ker π :=
      Submodule.span_le.mpr (fun z hz ↦ H z hz)
    rw [IsZLattice.span_top (K := ℝ)] at incl
    have e := incl (show (Pi.single i 1 : I → ℂ) ∈ (⊤ : Submodule ℝ _) from trivial)
    have : (Pi.single i 1 : I → ℂ) i = 0 := e
    simp at this
  let i₀ := Classical.arbitrary I
  obtain ⟨v,hv,hi⟩ := hit i₀
  let f : E →+ (I → ℂ) :=
    { toFun := fun a j ↦ χ j a * v j
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp [add_mul] }
  have inj : Function.Injective f := by
    intro a b hab
    exact (χ i₀).injective (mul_right_cancel₀ hi (congrFun hab i₀))
  let f₀ : 𝓞 E →ₗ[ℤ] Λ :=
    ((f.comp (algebraMap (𝓞 E) E).toAddMonoidHom).toIntLinearMap).codRestrict Λ
      (fun a ↦ stable a v hv)
  have inj₀ : Function.Injective f₀ := fun _ _ h ↦ Subtype.ext (inj (congrArg Subtype.val h))
  let L := LinearMap.range f₀
  have rank : Module.finrank ℤ L = Module.finrank ℤ Λ :=
    (LinearEquiv.ofInjective f₀ inj₀).finrank_eq.symm.trans
      ((RingOfIntegers.rank E).trans (dim.trans (ZLattice.rank ℝ Λ).symm))
  let : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have finite : Finite (Λ ⧸ L) := L.finiteQuotientOfFreeOfRankEq rank
  let n := L.toAddSubgroup.index
  have hn : n ≠ 0 := L.toAddSubgroup.index_ne_zero_iff_finite.mpr finite
  have multiple (x : I → ℂ) (hx : x ∈ Λ) : ∃ r : 𝓞 E, f r = n • x := by
    obtain ⟨r,hr⟩ := L.toAddSubgroup.nsmul_index_mem (⟨x,hx⟩ : Λ)
    exact ⟨r,congrArg Subtype.val hr⟩
  let J₀ : Submodule (𝓞 E) E :=
    { carrier := {a | f a ∈ Λ}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simpa only [Set.mem_ofPred_eq,map_add] using Λ.add_mem ha hb
      smul_mem' := by
        intro a b hb
        have h := stable a (f b) hb
        change (fun j ↦ χ j (a • b) * v j) ∈ Λ
        simpa only [Algebra.smul_def, map_mul, mul_assoc, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h }
  have frac : IsFractional (𝓞 E)⁰ J₀ := by
    refine ⟨(n : 𝓞 E), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn), ?_⟩
    intro a ha
    obtain ⟨r,hr⟩ := multiple (f a) ha
    refine ⟨r,inj ?_⟩
    simpa only [Nat.cast_smul_eq_nsmul,map_nsmul] using hr
  let J : FractionalIdeal (𝓞 E)⁰ E := ⟨J₀,frac⟩
  have repr (x : I → ℂ) (hx : x ∈ Λ) : ∃ a ∈ J, x = f a := by
    obtain ⟨r,hr⟩ := multiple x hx
    have he : f ((r : E) / n) = x := by
      ext j
      have h : χ j r * v j = (n : ℂ) * x j := by simpa [f] using congrFun hr j
      change χ j ((r : E) / n) * v j = x j
      rw [map_div₀,map_natCast,div_mul_eq_mul_div,div_eq_iff (Nat.cast_ne_zero.mpr hn),mul_comm (x j)]
      exact h
    exact ⟨_,show f ((r : E) / n) ∈ Λ from he ▸ hx, he.symm⟩
  refine ⟨v,J,?_,?_,fun z ↦ ⟨repr z,?_⟩⟩
  · intro j hj
    obtain ⟨x,hx,hj'⟩ := hit j
    obtain ⟨a,_,rfl⟩ := repr x hx
    exact hj' (by simp [f,hj])
  · change f 1 ∈ Λ
    simpa [f] using hv
  · rintro ⟨a,ha,rfl⟩
    exact ha

/-- A nonzero fractional ideal is the intersection of a finite idelic
lattice with the diagonal field, with the denominator kept in the idèle. -/
theorem exists_finiteGenerator_of_fractionalIdeal {E : Type} [Field E] [NumberField E]
    (J : FractionalIdeal (𝓞 E)⁰ E) (hJ : J ≠ 0) :
    ∃ α : (𝔸f E)ˣ, ∀ a : E, a ∈ J ↔ α.inv * algebraMap E (𝔸f E) a ∈ Ô E := by
  obtain ⟨d,I,hd,rfl⟩ := J.exists_eq_spanSingleton_mul
  have hI : I ≠ ⊥ := by rintro rfl; simp at hJ
  obtain ⟨ρ,hr,_,t,⟨ht,_,reduce⟩,_,_⟩ := exists_reduction_and_idele_generator hI
  have ideal (x : E) : x ∈ (I : FractionalIdeal (𝓞 E)⁰ E) ↔ t.inv * algebraMap E (𝔸f E) x ∈ Ô E := by
    have integral (hx : t.inv * algebraMap E (𝔸f E) x ∈ Ô E) : IsIntegral ℤ x := by
      apply algebraMap_mem_Ô.mp
      simpa using (Ô E).mul_mem ht hx
    have read (r : 𝓞 E) : r ∈ I ↔ t.inv * algebraMap E (𝔸f E) (r : E) ∈ Ô E := by
      have h := reduce (algebraMap (𝓞 E) (Ô E) r)
      rw [hr,Ideal.Quotient.eq_zero_iff_mem] at h
      exact h
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact (read r).mp hr
    · intro h
      exact ⟨⟨x,integral h⟩,(read _).mpr h,rfl⟩
  let c : Eˣ := Units.mk0 (d : E) (by exact_mod_cast hd)
  let u := c.map (algebraMap E (𝔸f E)).toMonoidHom
  refine ⟨u⁻¹ * t,fun x ↦ ?_⟩
  have rewriteIdeal : x ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (d : E)⁻¹ * (I : FractionalIdeal (𝓞 E)⁰ E) ↔
      ↑c * x ∈ (I : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mem_singleton_mul]
    change (∃ y ∈ _, x = c.inv * y) ↔ _
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro h
      exact ⟨_,h,(c.inv_mul_cancel_left x).symm⟩
  rw [rewriteIdeal,ideal,map_mul]
  change t.inv * (u.val * _) ∈ _ ↔ (t.inv * u.val) * _ ∈ _
  rw [mul_assoc]

end Colmez.Vacuum
