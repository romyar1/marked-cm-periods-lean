import ColmezArithmetic.SeparationVacuumStage
import ColmezArithmetic.SeparationVacuumGerm
import ColmezArithmetic.SeparationVacuumSection
import ColmezArithmetic.SeparationSizeProfile

/-!
# Primitive section, direct-image degree and transport

The direct-image degree is computed in any integral basis of the
global sections. The Taylor identity is imposed on the section itself
in its rationally translated charts. Its scalar in the unit vacuum
basis is then used both in the chain and in the height estimate.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {L E : Type} [Field L] [Field E] [CMType E] [WeilData E]
    {X : Over (Spec (of (𝓞 L)))} [AddObj X] {H : IntegralSection X}
    {σ : L →+* ℂ} (C : H.Chart σ E)

namespace IntegralSection.Chart

def Reading (c : ℂ) (b : ℝ) : Prop :=
  ∃ h : C.Signed, c = (C.exists_coeff h).choose ∧ C.frameLog = b

/-- A target reading records the norm of the coefficient, leaving the
phase to the chosen adelic theta functional. -/
def MetricReading (c : ℂ) (b : ℝ) : Prop :=
  ∃ u : ℂ, ‖u‖ = ‖c‖ ∧ C.Reading u b

theorem reading_spec {c : ℂ} {b : ℝ} (h : C.Reading c b) :
    c ≠ 0 ∧ C.read H.S = sectionFn E c ∧ C.frameLog = b := by
  obtain ⟨h,rfl,hb⟩ := h
  exact ⟨(C.exists_coeff h).choose_spec.1, (C.exists_coeff h).choose_spec.2,hb⟩

def taylor (u : Unit → E) (s : InfinitePlace E → ℂ) (v : InfinitePlace E × Unit → ℂ) :=
  taylorAtZero fun t : ℂ => ratShift (-u) (C.read H.S) (fun p => s p.1 * (t * v p))

theorem taylor_eq {c : ℂ} {b : ℝ} (h : C.Reading c b) (u : Unit → E)
    (s : InfinitePlace E → ℂ) (v : InfinitePlace E × Unit → ℂ) :
    C.taylor u s v = shiftedSeries u c s v := by
  rw [taylor, (C.reading_spec h).2.1]
  rfl

/-- One Taylor identity at each rational torsion displacement.
The target coordinates only have to agree modulo four times a
denominator in the two Tate frames. -/
def RationalTransport (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ) : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∀ u : Unit → E, N • u ∈ idealLattice E Unit →
    ∃ u' : Unit → Fibre E ρ, Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u' ∧
      ∀ v : InfinitePlace E × Unit → ℂ,
        (C.taylor u s v).map (ρ : ℂ →+* ℂ) =
          C'.taylor u' (t ∘ (places E ρ).symm) ((ρ ∘ v) ∘ Prod.map (places E ρ).symm id)

end IntegralSection.Chart
end Colmez.Vacuum

namespace Colmez.ChosenBottom.Stage
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)

/-- A single primitive section on the abelian scheme underlying the
Hodge chart. Here `b` is the log Haar norm of the integral *basis*.
The direct-image key formula implies the required mean control.
The polynomial bound also suffices for the same construction. -/
def PrimitiveSection : Prop :=
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (C₀ : H.Chart σ₀ s.L),
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    C₀.Reading (c σ₀) (b σ₀) ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ T : Tate s.L ρ, (∃ t ∈ D, T.t = algebraMap a.F s.L t) ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ C : H.Chart σ (Fibre s.L ρ), C.MetricReading (c σ) (b σ) ∧
        C₀.RationalTransport ρ C (s.direction M B g σ₀) (s.direction M B g σ)

set_option maxHeartbeats 800000 in
theorem primitive_section (h : s.PrimitiveSection M B g σ₀ c D)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) :
    s.RankOne M B g σ₀ c D ∧ s.ControlledMean M B (fun σ => log ‖c σ‖) := by
  obtain ⟨H,b,C₀,hd,h₀,hT⟩ := h
  have hread (σ : B.L →+* ℂ) :
      ∃ (F : Type) (_ : Field F) (_ : CMType F) (_ : WeilData F) (C : H.Chart σ F),
        C.MetricReading (c σ) (b σ) := by
    obtain ⟨ρ,hρ⟩ := New.exists_ringEquiv_extend rfl σ₀ σ σ₀.injective σ.injective
    have he : (ρ : ℂ →+* ℂ).comp σ₀ = σ := RingHom.ext hρ
    rw [← he]
    obtain ⟨T,_,C,hc,_⟩ := hT ρ
    exact ⟨Fibre s.L ρ,_,_,T.weil s.units_for_tate,C,hc⟩
  have hne (σ : B.L →+* ℂ) : c σ ≠ 0 := by
    obtain ⟨F,_,_,_,C,u,hu,hc⟩ := hread σ
    exact norm_ne_zero_iff.mp (hu ▸ norm_ne_zero_iff.mpr (C.reading_spec hc).1)
  refine ⟨⟨hj,hne,fun ρ => ?_⟩, ?_⟩
  · obtain ⟨T,ht,C,⟨c',hc',hc⟩,hr⟩ := hT ρ
    let W' := T.weil s.units_for_tate
    refine ⟨T,ht,c',hc',T.germ_of_rational s.units_for_tate ?_⟩
    intro N hN u hu
    obtain ⟨u',hu',he⟩ := hr N hN u hu
    refine ⟨u',hu',fun v => ?_⟩
    have hi := he v
    rw [C₀.taylor_eq h₀, C.taylor_eq hc] at hi
    exact hi
  · have hm (σ : B.L →+* ℂ) :
        ∃ u : ℂ, ‖u‖ = ‖c σ‖ ∧ ∃ (F : Type) (_ : Field F) (_ : CMType F) (_ : WeilData F)
          (C : H.Chart σ F), C.read H.S = sectionFn F u ∧ C.frameLog = b σ := by
      obtain ⟨F,f,t,w,C,u,hu,hc⟩ := hread σ
      exact ⟨u,hu,F,f,t,w,C,(C.reading_spec hc).2⟩
    choose u hu hr using hm
    have hu' (σ) : u σ ≠ 0 := by rw [← norm_ne_zero_iff,hu]; exact norm_ne_zero_iff.mpr (hne σ)
    have he := H.mean_coeff u b hu' hr
    simp_rw [hu] at he
    rw [ControlledMean, he]
    exact hd

end Colmez.ChosenBottom.Stage
