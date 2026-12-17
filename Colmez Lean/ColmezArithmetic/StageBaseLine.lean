import ColmezArithmetic.StageBaseChart
import ColmezArithmetic.SeparationIntegralGenerator
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness

/-!
# Extension of the integral principal section

Flatness gives a finite sum of pulled-back global sections. Rank one
collapses that sum to a single scalar, and one nonzero complex reading
detects the scalar.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CommRingCat NumberField
open scoped Classical
attribute [local instance 2000] New.instModuleObjInt
namespace Colmez.HodgeChart
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (C : HodgeChart K n)
    (T : Type) [Field T] [NumberField T] [Algebra K T] {I : Type}
    (L : LineBundle C.A.left I) (b : Module.Basis Unit (𝓞 K) (L.H0 (𝓞 K)))

abbrev extendLine : LineBundle (C.extend T).A.left I := L.pull (C.projection T).left

def extendSection : L.H0 (𝓞 K) →ₛₗ[algebraMap (𝓞 K) (𝓞 T)] (C.extendLine T L).H0 (𝓞 T) :=
  pullSections (X := C.A) (X' := (C.extend T).A) (L := L) (f := (C.projection T).left) (algebraMap (𝓞 K) (𝓞 T))
    (C.cartesian T).isPullback.w rfl

set_option maxHeartbeats 900000 in
theorem extend_spans (v : (C.extendLine T L).H0 (𝓞 T)) :
    ∃ c : 𝓞 T, c • C.extendSection T L (b ()) = v := by
  have : CompactSpace C.A.left := QuasiCompact.compactSpace_of_compactSpace C.A.hom
  have : QuasiSeparatedSpace C.A.left :=
    (quasiSeparated_iff_quasiSeparatedSpace C.A.hom).mp inferInstance
  have hflat : (algebraMap (𝓞 K) (𝓞 T)).Flat := by
    exact inferInstanceAs (Module.Flat (𝓞 K) (𝓞 T))
  obtain ⟨r,c,u,hu⟩ := CubePerf.DedekindUniq.exists_sum_sections_of_flat
    (algebraMap (𝓞 K) (𝓞 T)) hflat C.A (C.extend T).A (C.projection T).left
    (C.cartesian T).isPullback L v
  let a := fun j => b.repr (u j) ()
  have ha (j : Fin r) : a j • b () = u j := by simpa [a] using b.sum_repr (u j)
  refine ⟨∑ j, c j * algebraMap (𝓞 K) (𝓞 T) (a j), ?_⟩
  apply H0_ext
  intro i _ _ R x hx
  rw [hu i R x hx,H0_smul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← ha j,H0_smul,map_mul,mul_assoc]
  have hh : (Spec.preimage ((x ≫ (C.projection T).left) ≫ C.A.hom)).hom =
      (Spec.preimage (x ≫ (C.extend T).A.hom)).hom.comp (algebraMap (𝓞 K) (𝓞 T)) := by
    have hw : (C.projection T).left ≫ C.A.hom = (C.extend T).A.hom ≫ intBase K T :=
      (C.cartesian T).isPullback.w
    have hb : (x ≫ (C.projection T).left) ≫ C.A.hom =
        (x ≫ (C.extend T).A.hom) ≫ intBase K T :=
      (Category.assoc x (C.projection T).left C.A.hom).trans
        ((congrArg (fun a => x ≫ a) hw).trans (Category.assoc _ _ _).symm)
    rw [hb,Spec.preimage_comp]
    simp only [intBase,Spec.preimage_map]
    rfl
  rw [hh]
  rfl

set_option maxHeartbeats 900000 in
theorem extend_basis (σ : T →+* ℂ)
    (x : Over.mk (complexBase (σ.comp (algebraMap K T))) ⟶ C.A)
    (i : I) (hi : (b ()).val i (of ℂ) x.left ≠ 0) :
    ∃ b' : Module.Basis Unit (𝓞 T) ((C.extendLine T L).H0 (𝓞 T)),
      b' () = C.extendSection T L (b ()) := by
  let e : 𝓞 T →ₗ[𝓞 T] (C.extendLine T L).H0 (𝓞 T) :=
    LinearMap.toSpanSingleton (𝓞 T) ((C.extendLine T L).H0 (𝓞 T)) (C.extendSection T L (b ()))
  have inj : Function.Injective e := by
    intro a d he
    let y := (C.restrictPoints T σ).symm x
    have hy : y.left ≫ (C.projection T).left = x.left :=
      congrArg CommaMorphism.left ((C.restrictPoints T σ).apply_symm_apply x)
    have hh := congrArg (fun s : (C.extendLine T L).H0 (𝓞 T) => s.val i (of ℂ) y.left) he
    change (Spec.preimage (y.left ≫ (C.extend T).A.hom)).hom a *
        (b ()).val i (of ℂ) (y.left ≫ (C.projection T).left) =
      (Spec.preimage (y.left ≫ (C.extend T).A.hom)).hom d *
        (b ()).val i (of ℂ) (y.left ≫ (C.projection T).left) at hh
    have hw : y.left ≫ (C.extend T).A.hom = Spec.map (ofHom (σ.comp (algebraMap (𝓞 T) T))) :=
      Over.w y
    erw [hy,hw,Spec.preimage_map] at hh
    exact RingOfIntegers.ext (σ.injective (mul_right_cancel₀ hi hh))
  let f := LinearEquiv.ofBijective e ⟨inj,C.extend_spans T L b⟩
  refine ⟨(Module.Basis.singleton Unit (𝓞 T)).map f,?_⟩
  rw [Module.Basis.map_apply,Module.Basis.singleton_apply]
  exact LinearMap.toSpanSingleton_apply_one (𝓞 T) _ (C.extendSection T L (b ()))

end Colmez.HodgeChart
