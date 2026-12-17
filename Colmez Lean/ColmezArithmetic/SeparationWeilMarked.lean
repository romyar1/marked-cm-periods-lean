import ColmezArithmetic.SeparationWeilPeriods
import ColmezArithmetic.SeparationWeilStage

/-!
# Tate markings from division points alone

The marking at level N concerns only one generator, read through the
fixed exponential and the eigenchart. These identities determine the
whole transported lattice, including at bad primes.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Refinement
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

set_option maxHeartbeats 1250000 in
structure DivisionMarking (ρ : ℂ ≃+* ℂ) where
  T : Tate s.L ρ
  p : BottomFactor a.F
  norm : T.t = algebraMap a.F s.L p.t
  minimal : p.Minimal
  division :
    let _ := T.weil s.units_for_tate
    let σ := (ρ : ℂ →+* ℂ).comp σ₀
    ∀ (N : ℕ) (hN : N ≠ 0),
      (@axisMap (Fibre s.L ρ) (inferInstance : Field (Fibre s.L ρ))
        (inferInstance : CMType (Fibre s.L ρ)) _ _ _ _ B.C σ B.isogeny.action _ _
        (B.exponential h σ) _ (places s.L ρ).symm (s.markedAxes M B) _
        (s.direction_ne M B g σ) (halfPoint N (divisionGenerator (Fibre s.L ρ) hN))).left =
      specMap (ρ : ℂ →+* ℂ) ≫
        (@axisMap s.L (inferInstance : Field s.L) (inferInstance : CMType s.L)
          _ _ _ _ B.C σ₀ B.isogeny.action _ _ (B.exponential h σ₀) _ (Equiv.refl _) (s.markedAxes M B) _
          (s.direction_ne M B g σ₀) (halfPoint N (divisionGenerator s.L hN))).left


variable {s M B g σ₀ h} {H : IntegralSection B.C.A} {k : H.I} {ρ : ℂ ≃+* ℂ}
    (Q : s.DivisionMarking M B g σ₀ h ρ)

set_option maxHeartbeats 2000000 in
def DivisionMarking.tateMarking (R : s.OriginFrame M B g σ₀ h H k) (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y) :
    s.TateMarking M B g σ₀ h ρ := by
  let _ : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let _ := Q.T.weil s.units_for_tate
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  refine ⟨Q.T,Q.p,Q.norm,Q.minimal,?_,Q.division⟩
  have ha (v : InfinitePlace (Fibre s.L ρ)) (z : 𝓞 (Fibre s.L ρ)) :
      σ (B.φ (B.τ (s.markedAxes M B ((places s.L ρ).symm v)) (z : Fibre s.L ρ))) = Φ v z := by
    obtain ⟨w,rfl⟩ := (places s.L ρ).surjective v
    rw [Equiv.symm_apply_apply]
    exact (congrArg ρ (origin_axis marked w z)).trans (places_apply s.L ρ w (z : Fibre s.L ρ)).symm

  have act := R.chart.equivariant_of_axes (B.exponential h σ₀) _ _ _
    (s.direction_ne M B g σ₀) R.onAxes (origin_axis marked)
  let U := B.exponential h σ
  let p := Axis.linear (places s.L ρ).symm (s.markedAxes M B) (B.C.regular σ)
    (s.direction_ne M B g σ)
  let f := U.u.comp p.toLinearEquiv.toAddMonoidHom
  have act' (a : 𝓞 (Fibre s.L ρ)) (z : TorusSpace (Fibre s.L ρ)) :
      f (diagonal a z) = (show 𝓞 s.L from a) • f z := by
    change U.u (p (diagonal a z)) = (show 𝓞 s.L from a) • U.u (p z)
    unfold p
    rw [Axis.linear_action (F := Fibre s.L ρ) (places s.L ρ).symm (s.markedAxes M B)
      (B.C.regular σ) (s.direction_ne M B g σ) (fun i => B.φ.comp (B.τ i)) σ ha]
    exact U.action a (p z)
  have test := R.chart.tests_of_marking ρ f act act' Q.division
  let _ := U.lattice
  exact test.ker p (fun z => U.ker (p z))

end Colmez.ChosenBottom.Stage
