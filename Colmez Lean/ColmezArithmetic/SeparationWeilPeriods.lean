import ColmezArithmetic.SeparationWeilKernel
import ColmezArithmetic.SeparationWeilConstruct

/-!
# Galois transport of the full period lattice

The marked point at each level suffices even when the period lattice
of the target exponential has not been identified yet.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov NumberField CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
open WeilComparison

namespace WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E]

theorem diagonal_real (a : 𝓞 E) (u : Unit → E) :
    realImage ((a : E) • u) = diagonal a (realImage u) := by
  funext i
  rw [diagonal_apply,realImage_apply,realImage_apply,Pi.smul_apply,smul_eq_mul,map_mul,mul_div_assoc]

theorem from_half {D : Type} [AddCommGroup D] (f : TorusSpace E →+ D)
    {N : ℕ} (hN : N ≠ 0) (u : Unit → E) :
    f (realImage u) = -((4*N) • f (halfPoint N u)) := by
  rw [← map_nsmul,clear_half hN,realImage_neg,map_neg,neg_neg]

theorem change_injective {L : Type} [Field L] {σ : L →+* ℂ} (ρ : ℂ ≃+* ℂ)
    {A : Over (Spec (of (𝓞 L)))} {x y : Over.mk (complexBase σ) ⟶ A}
    (h : changePoint ρ σ ≫ x = changePoint ρ σ ≫ y) : x = y := by
  have h' := congrArg Over.Hom.left h
  change specMap (ρ : ℂ →+* ℂ) ≫ x.left = specMap (ρ : ℂ →+* ℂ) ≫ y.left at h'
  have he : specMap (ρ.symm : ℂ →+* ℂ) ≫ specMap (ρ : ℂ →+* ℂ) = 𝟙 _ := by
    rw [specMap,specMap,← Spec.map_comp]
    have hid : ofHom (ρ : ℂ →+* ℂ) ≫ ofHom (ρ.symm : ℂ →+* ℂ) = 𝟙 _ := by
      ext z
      exact ρ.symm_apply_apply z
    rw [hid,Spec.map_id]
  apply Over.OverMorphism.ext
  have h'' := congrArg (specMap (ρ.symm : ℂ →+* ℂ) ≫ ·) h'
  rwa [← Category.assoc,← Category.assoc,he,Category.id_comp,Category.id_comp] at h''

end WeilComparison

namespace IntegralSection.Chart
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (f : TorusSpace (Fibre E ρ) →+ (Over.mk (complexBase ((ρ : ℂ →+* ℂ).comp σ)) ⟶ B.A))
    (act : C.Equivariant) (act' : ∀ a : 𝓞 (Fibre E ρ), ∀ z, f (diagonal a z) = (show 𝓞 E from a) • f z)
    (hd : ∀ N : ℕ, ∀ hN : N ≠ 0, (f (halfPoint N (divisionGenerator (Fibre E ρ) hN))).left =
      specMap (ρ : ℂ →+* ℂ) ≫ (C.e (halfPoint N (divisionGenerator E hN))).left)

include act act' hd in
set_option maxHeartbeats 1800000 in
theorem tests_of_marking : TestsGenerators f := by
  intro N hN a
  let b : 𝓞 E := a
  have hd' : f (halfPoint N (divisionGenerator (Fibre E ρ) hN)) =
      changePoint ρ σ ≫ C.e (halfPoint N (divisionGenerator E hN)) := Over.OverMorphism.ext (hd N hN)
  have he : f (realImage ((a : Fibre E ρ) • divisionGenerator (Fibre E ρ) hN)) =
      changePoint ρ σ ≫ C.e (realImage ((b : E) • divisionGenerator E hN)) := by
    rw [diagonal_real,act',from_half f hN,hd',diagonal_real,act,C.real_of_half hN,
      ModuleObj.comp_smul,AddGrpObj.comp_neg,AddMonObj.comp_nsmul]
  rw [he]
  change _ ↔ (b : E) • divisionAddress E N ∈ New.stdLattice E Unit
  rw [← real_generated hN,← C.kernel]
  exact ⟨fun h => change_injective ρ (h.trans (comp_zero _).symm),fun h => by rw [h,comp_zero]⟩

end IntegralSection.Chart
end Colmez.Vacuum
