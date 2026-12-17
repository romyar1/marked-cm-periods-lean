import ColmezArithmetic.CanonicalSignatureGenerator
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A characteristic polynomial criterion for the CM representation

It suffices to find an eigenbasis for one operator with simple spectrum.
The integral generator lemma then gives simultaneous eigenvectors for
the actions of all algebraic integers.
-/
noncomputable section
open NumberField Polynomial Module
open scoped Classical
namespace Colmez.Signature
variable {E V ι : Type} [Field E] [NumberField E] [AddCommGroup V] [Module ℂ V]
    (R : 𝓞 E →+* Module.End ℂ V)

theorem eigen {t : 𝓞 E} (ht : Algebra.adjoin ℚ ({(t : E)} : Set E) = ⊤)
    (τ : E →ₐ[ℚ] ℂ) {v : V} (hv : R t v = τ (t : E) • v) (a : 𝓞 E) :
    R a v = τ (a : E) • v := by
  let f := τ.toRingHom.comp (algebraMap (𝓞 E) E)
  have aux (b : 𝓞 E) (hb : b ∈ Algebra.adjoin ℤ ({t} : Set (𝓞 E))) :
      R b v = f b • v := by
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact hv
    | algebraMap z =>
      change R (z : 𝓞 E) v = f (z : 𝓞 E) • v
      rw [map_intCast,map_intCast,Int.cast_smul_eq_zsmul]
      rfl
    | add x y _ _ hx hy => rw [map_add,LinearMap.add_apply,hx,hy,map_add,add_smul]
    | mul x y _ _ hx hy =>
      rw [map_mul,mul_apply_eq_comp,hy,map_smul,hx,map_mul,mul_comm,mul_smul]
  obtain ⟨n,hn,h⟩ := clear ht a
  have he := aux _ h
  rw [map_zsmul,map_zsmul,LinearMap.smul_apply,zsmul_eq_mul,mul_smul,
    Int.cast_smul_eq_zsmul] at he
  rw [← Int.cast_smul_eq_zsmul ℂ,← Int.cast_smul_eq_zsmul ℂ] at he
  exact (smul_right_injective V (by exact_mod_cast hn : (n : ℂ) ≠ 0)) he

variable [FiniteDimensional ℂ V] [Fintype ι]

set_option maxHeartbeats 800000 in
theorem charpoly_iff (e : ι → E →ₐ[ℚ] ℂ) (hi : Function.Injective e) :
    (∀ a : 𝓞 E, (R a).charpoly = ∏ i, (X - C (e i (a : E)))) ↔
      ∃ F : (ι → ℂ) ≃ₗ[ℂ] V, ∀ (a : 𝓞 E) (v : ι → ℂ),
        F (fun i => e i (a : E) * v i) = R a (F v) := by
  constructor
  · intro h
    obtain ⟨t,hd,ht⟩ := generator E
    let μ := fun i => e i (t : E)
    have he (i : ι) : (R t).HasEigenvalue (μ i) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,h,Polynomial.IsRoot.def,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μ])
    choose v hv using fun i => (he i).exists_hasEigenvector
    have hl := (R t).eigenvectors_linearIndependent' μ (hd.comp hi) v hv
    have hc : Fintype.card ι = finrank ℂ V := by
      have h0 := congrArg natDegree (h 0).symm
      rw [LinearMap.charpoly_natDegree] at h0
      simpa using h0
    let B := basisOfLinearIndependentOfCardEqFinrank' v hl hc
    have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hl hc
    refine ⟨B.equivFun.symm,fun a w => ?_⟩
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,hB,eigen R ht (e i) (hv i).apply_eq_smul a,mul_smul,smul_comm]
  · rintro ⟨F,hF⟩ a
    let D := Matrix.diagonal (fun i => e i (a : E))
    have he : F.conj D.mulVecLin = R a := by
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := F.surjective x
      change F (D.mulVec (F.symm (F v))) = R a (F v)
      rw [F.symm_apply_apply,← hF]
      exact congrArg F (funext (Matrix.mulVec_diagonal _ _))
    rw [← he,F.charpoly_conj,Matrix.charpoly_mulVecLin,Matrix.charpoly_diagonal]

end Colmez.Signature
