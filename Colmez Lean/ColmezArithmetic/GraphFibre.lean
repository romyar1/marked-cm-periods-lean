import ColmezArithmetic.FiniteExtensions
import ColmezArithmetic.SeparationTripleDescent
import ColmezArithmetic.SeparationIntegralLift
import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-!
# Algebraizing every diagonal map between CM period lattices

The uniformization retains the original lifts of all complex points.
The algebraic map is the one specified by the diagonal matrix, with no
change of basis on either lattice.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat SharedLean.CM
open CategoryTheory.MonoidalCategory
open scoped Classical
namespace Colmez.CMExponential
open Vacuum Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')

def fibreMap : (Fin n → ℂ) →+ ComplexPoint (fibre σ A) :=
  pointMap.symm.toAddMonoidHom.comp U.u

theorem point_fibre (z : Fin n → ℂ) : pointMap (U.fibreMap z) = U.u z :=
  pointMap.apply_symm_apply _

theorem fibre_left (z : Fin n → ℂ) :
    (U.fibreMap z).left ≫ (projection σ A).left = (U.u z).left :=
  (pointMap_left _).symm.trans (congrArg Over.Hom.left (U.point_fibre z))

set_option maxHeartbeats 1250000 in
def uniform : Uniformisation (fibre σ A) (Fin n → ℂ) := by
  let := U.lattice
  have hol (z : Fin n → ℂ) : HolomorphicAt (fun w => (U.fibreMap w).left) z := by
    apply holomorphic_fibre
    simp only [point_fibre]
    exact U.hol z
  have hi : IsHolomorphicImmersionAt (fun w => (U.fibreMap w).left) 0 := by
    refine ⟨hol 0,fun v hv => U.immersion.2 v ?_⟩
    have h : IsFirstOrderConst (fun w => (U.fibreMap w).left ≫ (projection σ A).left) 0 v :=
      hv.comp_hom _
    simp only [fibre_left] at h
    exact h
  refine ⟨U.fibreMap,Λ,pointMap.symm.surjective.comp U.surj,?_,?_,?_⟩
  · intro z
    rw [← pointMap.injective.eq_iff,point_fibre,map_zero,U.ker]
  · intro z
    rw [atGeneric_eq]
    exact immersive_at U.fibreMap hol hi z
  · intro W _ γ hγ
    let γ' := pointMap.toAddMonoidHom.comp γ
    have h : HolomorphicAt (fun w => (γ' w).left) 0 := by
      rw [atGeneric_eq] at hγ
      have he : (fun w => (γ' w).left) = fun w => (γ w).left ≫ (projection σ A).left :=
        funext fun w => pointMap_left (γ w)
      rw [he]
      exact hγ.comp_hom _
    obtain ⟨f,hf⟩ := U.universal γ' h
    refine ⟨f,fun w => pointMap.injective ?_⟩
    rw [point_fibre,hf]
    rfl

def Projective (A : Over (Spec (of ℂ))) [AddObj A] : Prop :=
  ∃ (J : Type) (_ : Finite J) (N : LineBundle A.left J),
    N.IsProjEmbedding A.hom ∧ N.picClass.ParallelogramLaw

set_option maxHeartbeats 1300000 in
theorem algebraic (hA : Projective (fibre σ A)) (hB : Projective (fibre σ B))
    (d : diagonalMaps Λ Λ') :
    ∃ f : fibre σ A ⟶ fibre σ B, IsAdditive f ∧
      ∀ z, U.fibreMap z ≫ f = V.fibreMap (d.val * z) := by
  obtain ⟨I,hI,N,hn,hp⟩ := hA
  obtain ⟨J,hJ,M,hm,hq⟩ := hB
  let F := (ContinuousLinearMap.mul ℂ (Fin n → ℂ)) d.val
  have h : ∀ z ∈ U.uniform.lattice, F z ∈ V.uniform.lattice := d.prop
  obtain ⟨f,hf,_⟩ := ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap
    U.uniform V.uniform F h hn hp hm hq
  exact ⟨f,hf⟩

end Colmez.CMExponential
