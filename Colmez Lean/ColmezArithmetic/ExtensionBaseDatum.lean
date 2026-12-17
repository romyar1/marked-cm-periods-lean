import ColmezArithmetic.DiagonalPeriods

/-!
# Recovering the equivariant exponential from diagonal period data

The derivative of every lifted scalar intertwines the period matrix with
the chart action. When the period matrix is diagonal, this identifies
the scalar with the prescribed diagonal matrix on the entire cover.
-/
noncomputable section
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMExponential
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    {u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hd : IsPeriodDatumOn A z σ u Λ P κ) (hp : P.det ≠ 0)

include hz hd hp in
set_option maxHeartbeats 800000 in
theorem of_period_spec [IsFullRankLattice Λ] (hc : ∀ a : 𝓞 E,
    (Matrix.diagonal fun i => σ (e i a)) * P = P * Matrix.diagonal fun i => σ (e i a)) :
    ∃ U : CMExponential A e σ Λ, U.u = u := by
  obtain ⟨_,hk,hs,hh,_,_,hder,_,hu⟩ := hd
  refine ⟨⟨u,hk,hs,hh,⟨hh 0,?_⟩,hu,?_⟩,rfl⟩
  · intro v hv
    have hin : LandsIn (u 0).left V := by
      rw [map_zero]
      exact hz.zero_landsIn (specMap_comp_genericBase σ)
    have he : P.mulVec (P⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hp.isUnit,Matrix.one_mulVec]
    have hzero : P⁻¹.mulVec v = 0 := by
      ext i
      rw [← hder (P⁻¹.mulVec v) i,he]
      exact isFirstOrderConst_iff.mp hv V (z i) hin
    rw [← he,hzero,Matrix.mulVec_zero]
  · intro a v
    let γ := (IsAddMonHom.addMonoidHom (a • 𝟙 A) _).comp u
    have hhγ : HolomorphicAt (fun v => (γ v).left) 0 :=
      (hh 0).comp_hom (a • 𝟙 A).left
    obtain ⟨F,hF⟩ := hu γ hhγ
    let R := LinearMap.toMatrix' F.toLinearMap
    have hR (x) : u (R.mulVec x) = a • u x := by
      rw [show R.mulVec x = F x from LinearMap.toMatrix'_mulVec _ _,hF,
        smul_eq_comp_smul_id]
      rfl
    have h := mul_eq_mul_of_equivariant hz σ u (hh 0) hp hder a R hR
    rw [Matrix.diagonal_map (map_zero σ),← hc] at h
    have he := congrArg (· * P⁻¹) h
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hp.isUnit,Matrix.mul_one] at he
    rw [← he,hR]

include hz hd hp in
theorem of_period [IsFullRankLattice Λ] (hc : ∀ a : 𝓞 E,
    (Matrix.diagonal fun i => σ (e i a)) * P = P * Matrix.diagonal fun i => σ (e i a)) :
    Nonempty (CMExponential A e σ Λ) :=
  (of_period_spec hz hd hp hc).nonempty

end Colmez.CMExponential
