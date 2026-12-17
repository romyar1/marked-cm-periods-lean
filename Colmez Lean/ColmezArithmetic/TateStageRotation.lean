import ColmezArithmetic.TateStagePoints
import ColmezArithmetic.SeparationWeilFiniteFrames

/-!
# Normalizing a stage while fixing its marked polarization

A torus identification before rescaling suffices for the prescribed
division marking. The marking at the initial embedding is unchanged.
-/
noncomputable section
open New New.Space New.Variety New.Arakelov NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Poincare
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {U : CMExponential B.A d σ Λ} {I : Type}
    {e : InfinitePlace E ≃ I} {i : I ≃ Fin n} {s s' : I → ℂ}
    {hs : ∀ j, s j ≠ 0} {hs' : ∀ j, s' j ≠ 0} {J : Type} {M : LineBundle B.A.left J} {k : J}

theorem FiniteMarking.congr_direction (Q : FiniteMarking U e i hs M k)
    (he : s' = s) : FiniteMarking U e i hs' M k := by
  subst s'
  exact Q

end Colmez.Vacuum.Poincare

namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)
    (q : (B.L →+* ℂ) → s.L) (hq : ∀ σ, q σ ≠ 0) (ho : q σ₀ = 1)

include ho in
set_option maxHeartbeats 1300000 in
theorem rotated_polarization {J : Type} {N : LineBundle B.C.A.left J} {k : J}
    (Q : s.FinitePolarization M B g σ₀ h N k) :
    s.FinitePolarization M B (g.rotated q hq) σ₀ h N k :=
  letI : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  show s.FinitePolarization M B (g.rotated q hq) σ₀ h N k from
  Poincare.FiniteMarking.congr_direction Q (s.direction_origin M B g σ₀ q hq ho)

include ho in
set_option maxHeartbeats 1900000 in
theorem rotated_division (marked : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (ρ : ℂ ≃+* ℂ) (D : WeilData (Fibre s.L ρ))
    (T : Tate s.L ρ) (p : BottomFactor a.F)
    (hn : T.t = algebraMap a.F s.L p.t) (hm : p.Minimal)
    (hj : (show s.L from (T.weil s.units_for_tate).j) *
        (q (ρ.toRingHom.comp σ₀) * star (q (ρ.toRingHom.comp σ₀))) = (show s.L from D.j))
    (he : ∀ (N : ℕ) (hN : N ≠ 0),
      (s.otherPoint M B g σ₀ h ρ
        (rationalImage D ((show Fibre s.L ρ from (q (ρ.toRingHom.comp σ₀))⁻¹) •
          divisionLift (T.weil s.units_for_tate) hN))).left =
        specMap ρ.toRingHom ≫ (s.firstPoint M B g σ₀ h
          (halfPoint N (divisionGenerator s.L hN))).left) :
    Nonempty (s.DivisionMarking M B (g.rotated q hq) σ₀ h ρ) := by
  refine ⟨⟨T,p,hn,hm,?_⟩⟩
  let V := T.weil s.units_for_tate
  intro _ _ N hN
  change (s.otherPoint M B (g.rotated q hq) σ₀ h ρ
      (halfPoint N (divisionGenerator (Fibre s.L ρ) hN))).left =
    specMap ρ.toRingHom ≫ (s.firstPoint M B (g.rotated q hq) σ₀ h
      (halfPoint N (divisionGenerator s.L hN))).left
  rw [s.firstPoint_rotated M B g σ₀ h q hq ho,← real_halfLift]
  exact (congrArg Over.Hom.left (s.otherPoint_rotated M B g σ₀ h ρ q hq marked V D hj
    (divisionLift V hN))).trans (he N hN)

end Colmez.ChosenBottom.Stage
