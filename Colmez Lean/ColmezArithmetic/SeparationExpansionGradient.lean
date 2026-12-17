import ColmezArithmetic.SeparationExpansionDescent
import Lib.Shimura.AbelianScheme.EtaleChartChange

/-!
# Reducing the derivative comparison to a finite matrix

An analytic arc has a dual-number point. Étale coordinates determine
the derivative of every regular function by applying the algebraic
gradient at the centre to the vector of first derivatives.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open TrivSqZeroExt PointFn
open scoped Classical
namespace Colmez.Vacuum

variable {S X : Scheme.{0}} {f : X ⟶ S} {V : X.Opens} {J : Type} [Fintype J] [DecidableEq J]
  {y : J → Γ(X, V)}

set_option maxHeartbeats 800000 in
theorem derivative_gradient (hV : IsAffineOpen V) (hy : IsEtaleChart f V y)
    {s : Spec (of ℂ) ⟶ S} {γ : ℂ → (Spec (of ℂ) ⟶ X)} (hγ : HolomorphicAt γ 0)
    (hbase : ∀ z, γ z ≫ f = s) (h₀ : LandsIn (γ 0) V) (a : Γ(X,V)) :
    deriv (fun z => ofSection a (of ℂ) (γ z)) 0 =
      ∑ j, ofSection (hy.gradient hV j a) (of ℂ) (γ 0) *
        deriv (fun z => ofSection (y j) (of ℂ) (γ z)) 0 := by
  let A := TrivSqZeroExt ℂ ℂ
  let p := specMap (algebraMap ℂ A)
  obtain ⟨x,hx⟩ := hγ.exists_isJet (M := ℂ) (LinearMap.applyₗ (1 : ℂ))
  let x₀ : Over.mk (p ≫ s) ⟶ Over.mk f := Over.homMk (p ≫ γ 0) (by change (p ≫ γ 0) ≫ f = p ≫ s; rw [Category.assoc,hbase])
  let x₁ : Over.mk (p ≫ s) ⟶ Over.mk f := Over.homMk x (hx.comp_base_eq hbase)
  have hh : specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ x₁.left =
      specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ x₀.left := by
    change specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ x = _ ≫ p ≫ γ 0
    rw [hx.fst_comp,← Category.assoc,← Spec.map_comp]
    change _ = Spec.map (𝟙 (of ℂ)) ≫ γ 0
    simp
  have h := hy.ofSection_eq_add_gradient hV (ψ := ofHom (fstHom ℂ ℂ ℂ).toRingHom)
    x₀ x₁ (h₀.comp p) hh a
  have h1 (u : Γ(X,V)) : ofSection u (of (TrivSqZeroExt ℂ ℂ)) x₁.left =
      inl (ofSection u (of ℂ) (γ 0)) +
      inr (deriv (fun z => ofSection u (of ℂ) (γ z)) 0) :=
    hx.ofSection_eq h₀ u
  have h0 (u : Γ(X,V)) : ofSection u (of (TrivSqZeroExt ℂ ℂ)) x₀.left =
      inl (ofSection u (of ℂ) (γ 0)) :=
    isRegularOn_ofSection u (ofHom (algebraMap ℂ A)) _ h₀
  simp only [h1,h0,add_sub_cancel_left] at h
  have hh' := congrArg TrivSqZeroExt.snd h
  simp only [snd_add,snd_inl,zero_add,snd_inr,snd_sum] at hh'
  refine hh'.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm,inl_mul_inr,snd_inr,smul_eq_mul]

end Colmez.Vacuum
