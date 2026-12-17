import ColmezArithmetic.CoherentLifts
import ColmezArithmetic.ConjConjugate

/-!
# The integral polarization of a signed period chart

The projective class descends along the generic projection because it
is a power of the original integral class. In the signed axes its map
to the dual scheme is negative multiplication by that same exponent.
-/
noncomputable section
open New New.Arakelov New.Variety New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open CategoryTheory.Limits ERH.Colmez
open scoped Classical
namespace Colmez
open Vacuum Vacuum.Refinement Vacuum.IdealPeriods Colmez.Graph
attribute [local instance 2000] New.instModuleObjInt
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {σ : L →+* ℂ} {e : Fin n → E →ₐ[ℚ] L} {Λ Δ : Submodule ℤ (Fin n → ℂ)}

namespace CMExponential
variable {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]

omit [WeilData E] in
theorem uniform_of_point {U : CMExponential A e σ Λ} {V : CMExponential A e σ Δ}
    (h : U.u = V.u) : U.uniform = V.uniform := by
  have aux (u v : Uniformisation (fibre σ A) (Fin n → ℂ))
      (h : u.expMap = v.expMap) : u = v := by
    have hl : u.lattice = v.lattice := by
      ext x
      rw [u.eq_zero_iff,v.eq_zero_iff,h]
    cases u
    cases v
    cases h
    cases hl
    rfl
  apply aux
  change U.fibreMap = V.fibreMap
  simp only [fibreMap,h]

private theorem power_generic {J I : Type} {M : LineBundle A.left I}
    {N : LineBundle (fibre σ A).left J} {d : ℕ}
    (hc : N.picClass = d • (M.pull (projection σ A).left).picClass) :
    ∃ c : Pic (generic A).left, N.picClass = c.pull (genericProjection σ A).left := by
  refine ⟨d • M.picClass.pull (pullback.fst A.hom (genericBase L)),?_⟩
  rw [map_nsmul,← Pic.pull_comp,genericProjection_fst,Pic.pull_picClass]
  exact hc

omit [NumberField L] in
private theorem negative_scalar (A : Over (Spec (of (𝓞 L)))) [IsAbelianScheme A] (d : ℕ) :
    IsAdditive (-(d • 𝟙 A)) := by
  apply isAdditive_of_universal
  simp [AddGrpObj.comp_neg,AddMonObj.comp_nsmul,smul_add,add_comm]

variable {M : CubicalFibreModel (Spec (of (𝓞 L)))} [ModuleObj (𝓞 E) M.group]
    (U : CMExponential M.group e σ Λ)
    (V : CMExponential M.group e σ ((hodgePeriodPairing _).dualSubmodule Λ))

theorem polarizing_of_signed (b : InfinitePlace E ≃ Fin n)
    (native : SignedAxes M σ E (markedExpMap (M := M) (U.uniform.ofLinearEquiv (placeCoordinates b))))
    (same : U.u = V.u)
    {J : Type} [Finite J] {N : LineBundle (fibre σ M.group).left J} {d : ℕ}
    (emb : N.IsProjEmbedding (fibre σ M.group).hom) (par : N.picClass.ParallelogramLaw)
    (cls : N.picClass = d • (M.line.pull (projection σ M.group).left).picClass) :
    U.PolarizingLine V N := by
  obtain ⟨H,χ,D,r,_,_,hd,hs,_,_,_,he,_⟩ :=
    exists_polarisationHom U.uniform V.uniform rfl emb par emb par
  refine ⟨emb,par,power_generic cls,H,χ,D,r,hd,hs,he,-(d • 𝟙 _),negative_scalar _ _,?_⟩
  have hm (x y) : H.riemannForm x y = d • (fockForm (Fin n)).riemannForm x y := by
    obtain ⟨x,rfl⟩ := (placeCoordinates b).surjective x
    obtain ⟨y,rfl⟩ := (placeCoordinates b).surjective y
    have h := placeCoordinates_pairing b x y
    rw [hodgePeriodPairing_eq_neg_riemannForm,hodgePeriodPairing_eq_neg_riemannForm] at h
    rw [neg_injective h]
    exact Vacuum.IdealPeriods.comparison U.uniform (placeCoordinates b) native emb.isLinearSystem cls D hd hs x y
  have hr (x) : r x = -(d • x) := by
    apply LinearMap.ker_eq_bot.mp (hodgePeriodPairing_nondegenerate _).ker_eq_bot
    apply LinearMap.ext
    intro y
    rw [he,hm,map_neg,map_nsmul]
    simp only [LinearMap.neg_apply,LinearMap.smul_apply,hodgePeriodPairing_eq_neg_riemannForm,
      smul_neg,neg_neg]
  intro x
  rw [hr,same,map_neg,map_nsmul,AddGrpObj.comp_neg,AddMonObj.comp_nsmul,Category.comp_id]

end CMExponential
end Colmez
