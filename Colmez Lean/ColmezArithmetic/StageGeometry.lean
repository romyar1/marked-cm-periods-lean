import ColmezArithmetic.StagePairing
import ColmezArithmetic.SeparationLiftDescent
import ColmezArithmetic.SeparationVacuumComparison
import ColmezArithmetic.LiftTheorem

/-!
# The stage from a kernel pairing and a geometric model

We quantify over an integral theta section before any choice of
independent columns. The common normal field, algebraicity of the
upper integral and comparison after a change of model follow from
the division laws and the described geometric extension property.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Classical
namespace Colmez.ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod}

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (P : AbsolutePeriod) (D₀ : Budget a)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (U : Finset a.F)
    (ha : ArchSize a.Q x)

set_option maxHeartbeats 1200000 in
def Geometry : Prop :=
  ∃ (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    (t : s.Tensor hx l hc M B g σ₀ (s.tensorPowers (c σ₀))),
    let C := s.integral hx l hc M B g σ₀ (s.tensorPowers (c σ₀)) t
    s.DivisionSection M B g σ₀ c U ∧ Nonempty (s.KernelPairing hx l hc u ha C) ∧
      s.GeometryOver hx l hc M P D₀ B g u U σ₀ (c σ₀) C

set_option maxHeartbeats 1200000 in
theorem lift_of_geometry (A₀ : CMModel (ω.comp j) S) (hd : DecayRange a U x)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (h : s.Geometry hx l hc M P D₀ u U ha) :
    s.Lift hx l hc M P D₀ u U ha := by
  obtain ⟨B,g,σ₀,c,t,hc₀,⟨q⟩,hgeo⟩ := h
  have h₀ := s.primitive_of_division M B g σ₀ c U hc₀
  have hr := (s.primitive_section M B g σ₀ c U h₀ hj).1
  exact ⟨B,g,σ₀,_,t,s.seesaw_of_pairing hx l hc u ha _ q,
    s.descent_of_geometry hx l hc M P D₀ B g u U σ₀ A₀ c t hr hd hgeo⟩

end Stage

def Geometries (a : ChosenBottom S ((ω.comp j).comp τ)) (P : AbsolutePeriod) : Prop :=
  ∃ U : Finset a.F, ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : D x * A x = T x)
    (ha : ArchSize a.Q x) (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    s.Geometry hx l hc M P (a.imageBudget a.charges) (s.action hx l hc) U ha

set_option maxHeartbeats 900000 in
theorem lifts_of_geometry (A₀ : CMModel (ω.comp j) S) (h : a.Geometries P) : a.Lifts P := by
  obtain ⟨U, h⟩ := h
  refine ⟨U, ?_⟩
  filter_upwards [h, Stage.decay_range (a := a) U] with x h₀ hd hx hc ha s l M
  let : WeilData s.L := s.weil.some.data
  exact s.lift_of_geometry hx l hc M P (a.imageBudget a.charges) (s.action hx l hc)
    U ha A₀ hd s.weil.some.j_eq (h₀ hx hc ha s l M)

end Colmez.ChosenBottom
