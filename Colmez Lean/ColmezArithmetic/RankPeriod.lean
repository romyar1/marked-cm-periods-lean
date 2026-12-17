import Lib.Weil.Periods.BesselIntegral
import Lib.Weil.Periods.Equivariant
import Lib.Adelic.AutomorphicForms.Cuspidality
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Riesz realization of the Bessel period

Adapted from Axiom Math, `New/UpperBound/Objects/PoincareMap.lean`,
lines 32–59 and 121–173 at revision c578e9b1, under Apache 2.0.
See `third_party/erh-totally-real`. Here the source forms and the
odd grading are arbitrary, and one prescribes the finite level
directly on the space of tests.
-/

noncomputable section

open New New.Space New.Grading NumberField MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Colmez.RankChain

section Riesz

variable {M F : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem inner_bijective : Function.Bijective (innerₛₗ ℂ (E := F)).flip := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  refine ⟨fun z z' he ↦ ext_inner_left ℂ (LinearMap.congr_fun he), fun l ↦ ?_⟩
  let z : F := (InnerProductSpace.toDual ℂ F).symm
    ((starRingEnd ℂ).toSemilinearMap ∘ₛₗ l).toContinuousLinearMap
  have hz (y : F) : inner ℂ z y = conj (l y) := InnerProductSpace.toDual_symm_apply
  refine ⟨z, LinearMap.ext fun y ↦ ?_⟩
  rw [LinearMap.flip_apply, innerₛₗ_apply_apply, ← inner_conj_symm, hz, Complex.conj_conj]

def riesz (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) : M →ₗ[ℂ] F :=
  (LinearEquiv.ofBijective (innerₛₗ ℂ).flip inner_bijective).symm.toLinearMap.comp B

theorem inner_riesz (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (x : M) (y : F) :
    ⟪y, riesz B x⟫_ℂ = B x y := by
  have h : (innerₛₗ ℂ).flip (riesz B x) = B x :=
    (LinearEquiv.ofBijective (innerₛₗ ℂ).flip inner_bijective).apply_symm_apply (B x)
  rw [← h, LinearMap.flip_apply, innerₛₗ_apply_apply]

end Riesz

variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (hs : Odd s) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (g : G E ε)
    (a : GInf E ε → ℂ) (J : Subgroup (Gf E ι))

theorem bessel_integrable {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.1 * g)) Y.besselMeasure := by
  refine integrable_of_isCocompact Y.isCocompact_ratBessel
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have hr : γ.1 ∈ V.Γ := (Subgroup.mem_subgroupOf.1 hγ).1
  rw [hW.rat_mul γ hr, Subgroup.coe_mul, mul_assoc, hy.rat_mul γ hr]

set_option maxHeartbeats 800000 in
/-- The weak period, tested against principal or other fixed-level forms. -/

def weakPeriod :
    AlgForm X κ e →ₗ[ℂ] levelSpace (V.formRep a) J →ₗ⋆[ℂ] ℂ :=
  have hint (φ : AlgForm X κ e) (y : levelSpace (V.formRep a) J) :
      Integrable (fun r : Y.besselGroup ↦ Y.sourceFn t φ r * conj (y.val (r.val * g)))
        Y.besselMeasure :=
    bessel_integrable Y g (W := Y.sourceFn t φ) (y := star y.val.val)
      (Y.isEquivariant_sourceFn hs t φ) y.val.2.toIsAutomorphic.conj
  have hadd (y z : V.Form a) (x : G E ε) : (y + z) x = y x + z x := rfl
  have hsmul (c : ℂ) (y : V.Form a) (x : G E ε) : (c • y) x = c * y x := rfl
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun (φ : AlgForm X κ e) (y : levelSpace (V.formRep a) J) ↦
      ∫ r : Y.besselGroup, Y.sourceFn t φ r * conj (y.val (r.val * g)) ∂Y.besselMeasure)
    (fun φ ψ y ↦ by simp [sourceFn_add, add_mul, integral_add (hint φ y) (hint ψ y)])
    (fun c φ y ↦ by simp [sourceFn_smul, mul_assoc, integral_const_mul])
    (fun φ y y' ↦ by simp [hadd, mul_add, integral_add (hint φ y) (hint φ y')])
    (fun c φ y ↦ by simp [hsmul, mul_left_comm _ (conj c), integral_const_mul])

variable [FiniteDimensional ℂ (levelSpace (V.formRep a) J)]

def period : AlgForm X κ e →ₗ[ℂ] levelSpace (V.formRep a) J :=
  riesz (weakPeriod Y hs t g a J)

theorem period_pair (φ : AlgForm X κ e) (y : levelSpace (V.formRep a) J) :
    ⟪y, period Y hs t g a J φ⟫_ℂ =
      ∫ r : Y.besselGroup, Y.sourceFn t φ r * star (y.val (r.val * g)) ∂Y.besselMeasure :=
  inner_riesz (weakPeriod Y hs t g a J) φ y

end Colmez.RankChain
