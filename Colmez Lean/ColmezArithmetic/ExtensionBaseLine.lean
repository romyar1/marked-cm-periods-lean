import ColmezArithmetic.ExtensionBaseHodge

/-!
# Extending a saturated inclusion into an invertible line

The retraction of a saturated inclusion over a Dedekind ring extends
with the inclusion. On the ambient line, extending via the new algebra
agrees with extending via the new coefficient ring by the pushout law.
-/
noncomputable section
open NumberField Module SharedLean.CM TensorProduct
open scoped Classical TensorProduct
namespace Colmez.HodgeChart

section
variable {R M H : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup H] [Module R H] [Module.IsTorsionFree R H]

theorem saturated_of_retraction (j : M →ₗ[R] H) (g : H →ₗ[R] M) (h : ∀ x, g (j x) = x) :
    Module.IsTorsionFree R (H ⧸ LinearMap.range j) := by
  let p := LinearMap.range j
  let t : H →ₗ[R] H := LinearMap.id - j ∘ₗ g
  have ht : p ≤ LinearMap.ker t := by
    rintro _ ⟨x,rfl⟩
    change j x - j (g (j x)) = 0
    rw [h,sub_self]
  let e := p.liftQ t ht
  have hi : Function.LeftInverse p.mkQ e := by
    intro y
    obtain ⟨x,rfl⟩ := p.mkQ_surjective y
    change p.mkQ (x - j (g x)) = p.mkQ x
    have hx : p.mkQ (j (g x)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [map_sub,hx,sub_zero]
  exact Function.Injective.moduleIsTorsionFree e hi.injective (map_smul e)

end

section
variable {R S D M V H I : Type} [CommRing R] [CommRing S] [CommRing D]
    [IsDedekindDomain R] [Algebra R S] [Algebra R D] [Module.Finite R D]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] [AddCommGroup H] [Module R H] [Module D H] [IsScalarTower R D H]
    [Module.Invertible D H]

set_option maxHeartbeats 1500000 in
theorem extend_invertible (B : Type) [CommRing B] [Algebra R B] [Algebra S B] [Algebra D B]
    [IsScalarTower R D B] [IsScalarTower R S B] [Algebra.IsPushout R S D B]
    [Module.IsTorsionFree S B]
    {j : M →ₗ[R] V} (hj : IsBaseChange S j) (f : M →ₗ[R] H) (hf : Function.Injective f)
    (ht : Module.IsTorsionFree R (H ⧸ LinearMap.range f))
    (a : I → End R M) (a' : I → End S V) (b : I → D) (b' : I → B)
    (ha : ∀ i x, a' i (j x) = j (a i x)) (hb : ∀ i, algebraMap D B (b i) = b' i)
    (he : ∀ i x, f (a i x) = b i • f x) :
    ∃ F : V →ₗ[S] (B ⊗[D] H), Function.Injective F ∧
      Module.IsTorsionFree S ((B ⊗[D] H) ⧸ LinearMap.range F) ∧
      ∀ i x, F (a' i x) = b' i • F x := by
  have : Module.Finite R H := Module.Finite.trans (R := R) (A := D) (M := H)
  obtain ⟨g,hg⟩ := saturated_retraction f hf ht
  let u := (TensorProduct.mk D B H 1).restrictScalars R
  have hu : IsBaseChange S u := by
    apply IsBaseChange.of_equiv (Algebra.IsPushout.cancelBaseChange R S D B H).symm
    intro y
    rw [Algebra.IsPushout.cancelBaseChange_symm_tmul,map_one]
    rfl
  let F := hj.lift (u ∘ₗ f)
  let G := hu.lift (j ∘ₗ g)
  have hG : Function.LeftInverse G F := by
    intro x
    have hs : ∀ y, g (f y) = (1 : R) • y := by simpa only [one_smul] using hg
    simpa only [map_one,one_smul] using extend_splitting hj hu f g 1 hs x
  have : Module.IsTorsionFree S (B ⊗[D] H) := Module.IsTorsionFree.trans B
  refine ⟨F,hG.injective,saturated_of_retraction F G hG,fun i x => ?_⟩
  have hc (y : H) : b' i • u y = u (b i • y) := by
    change b' i • ((1 : B) ⊗ₜ[D] y) = (1 : B) ⊗ₜ[D] (b i • y)
    rw [← hb,algebraMap_smul,TensorProduct.tmul_smul]
  exact extend_intertwines (u := u) hj f (a i) ((b i) • LinearMap.id) (a' i)
    ((b' i) • LinearMap.id) (he i) (ha i) hc x

end
end Colmez.HodgeChart
