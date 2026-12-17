import ColmezArithmetic.CanonicalTangent
import ColmezArithmetic.CanonicalTangentUniform

/-!
# From the dual-number representation to the complex action

Both descriptions of a CM type can be tested in any generic Lie chart.
The dimension needed for the exponential follows from the dimension of
the tangent representation, without a separate assumption on the scheme.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {σ : L →+* ℂ} {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    {m : 𝓞 E → Matrix (Fin n) (Fin n) (of L)} {S : EmbeddingType E}
    (hz : IsLieChart A (genericBase L) V z m)

include hz in
set_option maxHeartbeats 1400000 in
theorem tangentType_iff_basis (b : Fin n ≃ ↥S.val) :
    HasTangentType A σ S ↔ TangentBasis σ m (fun i => (b i).val) := by
  let T : (↥S.val → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ b
  let H := tangentChart σ hz
  have hd (a : 𝓞 E) (v : ↥S.val → ℂ) :
      T (fun i => i.val (a : E) * v i) =
        (Matrix.diagonal fun i => (b i).val (a : E)).mulVec (T v) := by
    funext i
    rw [Matrix.mulVec_diagonal]
    rfl
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨T.symm.trans (F.trans H.symm),fun a w => ?_⟩
    obtain ⟨v,rfl⟩ := T.surjective w
    rw [← hd]
    simp only [LinearEquiv.trans_apply,T.symm_apply_apply]
    apply H.injective
    apply Subtype.ext
    rw [H.apply_symm_apply]
    exact (hF a v).trans (by
      have he := tangentChart_action σ hz a (H.symm (F v))
      change _ = a • (H (H.symm (F v))).val at he
      rw [H.apply_symm_apply] at he
      exact he.symm)
  · rintro ⟨F,hF⟩
    refine ⟨T.trans (F.trans H),fun a v => ?_⟩
    change (H (F (T _))).val = a • (H (F (T v))).val
    rw [hd,hF]
    exact tangentChart_action σ hz a _

set_option maxHeartbeats 1300000 in
theorem HasTangentType.complex (ht : HasTangentType A σ S) :
    ∃ (n : ℕ) (e : Fin n → E →ₐ[ℚ] ℂ), Function.Injective e ∧ Set.range e = S.val ∧
      SmoothOfRelativeDimension n A.hom ∧ ComplexLieType A σ e := by
  obtain ⟨d,hs⟩ := IsAbelianScheme.exists_relativeDimension_numberRing A
  obtain ⟨W,w,r,h⟩ := exists_isLieChart (O := 𝓞 E) hs (genericBase L)
  have hc : IsLieChart A (genericBase L) W w (fun a => (r a).map (𝟙 (of L))) := h (by simp)
  have he : Fintype.card ↥S.val = d := by
    obtain ⟨F,_⟩ := ht
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      (F.trans (tangentChart σ hc).symm).finrank_eq
  let b := (Fintype.equivFinOfCardEq he).symm
  refine ⟨d,fun i => (b i).val,Subtype.val_injective.comp b.injective,?_,hs,
    TangentBasis.complexLieType hc hs ((tangentType_iff_basis hc b).mp ht)⟩
  ext τ
  exact ⟨by rintro ⟨i,rfl⟩; exact (b i).property,
    fun hτ => ⟨b.symm ⟨τ,hτ⟩,congrArg Subtype.val (b.apply_symm_apply _)⟩⟩

set_option maxHeartbeats 1200000 in
theorem ComplexLieType.tangent {e : Fin n → E →ₐ[ℚ] ℂ} (hu : ComplexLieType A σ e)
    (hi : Function.Injective e) (hr : Set.range e = S.val)
    (hs : SmoothOfRelativeDimension n A.hom) : HasTangentType A σ S := by
  obtain ⟨W,w,r,h⟩ := exists_isLieChart (O := 𝓞 E) hs (genericBase L)
  have hc : IsLieChart A (genericBase L) W w (fun a => (r a).map (𝟙 (of L))) := h (by simp)
  let b : Fin n → ↥S.val := fun i => ⟨e i,by rw [← hr]; exact Set.mem_range_self i⟩
  have hb : Function.Bijective b := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),fun τ => ?_⟩
    have hτ : τ.val ∈ Set.range e := hr.symm ▸ τ.property
    obtain ⟨i,hi⟩ := hτ
    exact ⟨i,Subtype.ext hi⟩
  exact (tangentType_iff_basis hc (Equiv.ofBijective b hb)).mpr (hu.basis hc)

end Colmez
