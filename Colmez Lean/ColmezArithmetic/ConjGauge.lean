/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedFibrePolarization.lean, lines 60–87,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Derivatives.Vacuum.CubicalFrameRoot
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Transport a theta frame and adjust its symmetric part
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Complex New.ThetaTori

set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1300000

variable {E : Type} [Field E] [CMType E] [WeilData E]
local notation "W" => InfinitePlace E × Unit → ℂ
local notation "H" => fockForm (InfinitePlace E × Unit)
local notation "Λ" => realLattice E Unit

/-- Replace the symmetric part of an Appell–Humbert frame by a quadratic exponential.
This preserves the semicharacter. -/
theorem gauge {Y : Scheme.{0}} {I : Type} {R : LineBundle Y I}
    {t : W → (Spec (of ℂ) ⟶ Y)} {B : RealComplexForm W} {χ : W → ℂ}
    (F : AnalyticPowerFrame R t 1) (data : IsAppellHumbert (L := Λ) B χ)
    (shift : ∀ l ∈ Λ, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (form : B.riemannForm = RealComplexForm.riemannForm H) :
    ∃ (ξ : W → ℂ) (D : AnalyticPowerFrame R t 1), IsAppellHumbert (L := Λ) H ξ ∧
      ∀ l ∈ Λ, ∀ z i, LandsIn (t z) (R.opens i) →
        D.value (z+l) i = ξ l * exp (H l z + H l l / 2) * D.value z i := by
  have marked : IsAppellHumbert (L := Λ) H χ :=
    ⟨(isHermitianAction_realLattice E Unit).isAppellHumbert.re_symm, data.norm_eq_one,
      fun l hl m hm ↦ form ▸ data.semicharacter l hl m hm⟩
  let Q := H - B
  have sym (x y : W) : Q x y = Q y x := by
    have h := data.sub_eq_riemannForm (u := x) (v := y)
    rw [form] at h
    change H x y - B x y = H y x - B y x
    linear_combination marked.sub_eq_riemannForm (u := x) (v := y) - h
  let g (z : W) := exp (Q z z / 2)
  have hQ : Differentiable ℂ (fun z : W ↦ Q z z) := (differentiable_of_symm Q sym).clm_apply differentiable_id
  have diff : Differentiable ℂ g := by simpa only [g, div_eq_mul_inv] using (hQ.mul_const (2 : ℂ)⁻¹).cexp
  have hol (z : W) : AnalyticAt ℂ g z := analyticAt_of_eventually_differentiableAt (.of_forall diff)
  refine ⟨χ, ⟨fun z i ↦ g z * F.value z i, fun z i hi ↦ mul_ne_zero (exp_ne_zero _) (F.unit z i hi),
    fun z i hi ↦ (hol z).mul (F.analytic z i hi),
    fun z i j hi hj ↦ by rw [mul_assoc, F.changeChart z i j hi hj]⟩, marked, ?_⟩
  intro l hl z i _
  change g (z+l) * F.value (z+l) i = _ * (g z * F.value z i)
  rw [shift l hl]
  have exponent : Q (z+l) (z+l) / 2 + (B l z + B l l / 2) = (H l z + H l l / 2) + Q z z / 2 := by
    simp only [map_add, _root_.add_apply, sym z l]
    simp only [Q, _root_.sub_apply]
    ring
  have e := congrArg exp exponent
  rw [exp_add (Q (z+l) (z+l) / 2), exp_add (H l z + H l l / 2)] at e
  dsimp only [g]
  linear_combination χ l * F.value z i * e


/-- Pull the frame and its Appell–Humbert data through a complex-linear chart
and gauge it directly from the alternating form comparison. -/
theorem gauge_pull {Y : Scheme.{0}} {I : Type} {R : LineBundle Y I}
    {V : Type} [FinComplexSpace V] {t : V → (Spec (of ℂ) ⟶ Y)}
    {B : RealComplexForm V} {χ : V → ℂ} {Δ : Submodule ℤ V}
    (F : AnalyticPowerFrame R t 1) (data : IsAppellHumbert (L := Δ) B χ)
    (shift : ∀ l ∈ Δ, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (p : W ≃L[ℂ] V) (hp : ∀ l ∈ Λ, p l ∈ Δ)
    (form : ∀ x y, B.riemannForm (p x) (p y) = RealComplexForm.riemannForm H x y) :
    ∃ (ξ : W → ℂ) (D : AnalyticPowerFrame R (fun z => t (p z)) 1),
      IsAppellHumbert (L := Λ) H ξ ∧
      ∀ l ∈ Λ, ∀ z i, LandsIn (t (p z)) (R.opens i) →
        D.value (z+l) i = ξ l * exp (H l z + H l l / 2) * D.value z i := by
  let G : AnalyticPowerFrame R (fun z => t (p z)) 1 :=
    ⟨fun z i => F.value (p z) i, fun z i => F.unit (p z) i,
      fun z i hi => (F.analytic (p z) i hi).comp (p.toContinuousLinearMap.analyticAt _),
      fun z i j => F.changeChart (p z) i j⟩
  let C := B.pullForm p.toContinuousLinearMap
  have ah : IsAppellHumbert (L := Λ) C (fun z => χ (p z)) := by
    refine ⟨fun x y => data.re_symm _ _, fun l hl => data.norm_eq_one _ (hp _ hl), ?_⟩
    intro l hl m hm
    rw [map_add]
    exact data.semicharacter _ (hp _ hl) _ (hp _ hm)
  refine gauge (E := E) G ah ?_ (LinearMap.ext fun x => LinearMap.ext fun y => form x y)
  intro l hl z i
  change F.value (p (z+l)) i = _
  rw [map_add]
  exact shift _ (hp _ hl) _ _

end Colmez.Vacuum.IdealPeriods
