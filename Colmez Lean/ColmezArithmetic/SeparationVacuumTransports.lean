import ColmezArithmetic.SeparationVacuumStage
import ColmezArithmetic.SeparationAuxSum

/-!
# The transport hypothesis for the full upper chain

A single rank-one germ comparison supplies all upper arrows,
with the identity on the finite coordinates and the exact exterior
power of the rank-one scalar on each arrow.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real Filter
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)

set_option maxHeartbeats 800000 in
theorem transports_of_rankOne (h : s.RankOne M B g σ₀ c D) (hD : DecayRange a D x) :
    s.Transports M B g (fun σ => log ‖c σ‖) σ₀ (fun r => c σ₀ ^ Fintype.card (Cells x r)) := by
  intro σ
  obtain ⟨ρ,hρ,T,ht,c',hc,hg⟩ := h.at_embedding s M B g σ₀ c D σ
  refine ⟨ρ,hρ,fun r _ => ?_⟩
  let W' := T.weil s.units_for_tate
  let V := (stdSpace (Fibre s.L ρ) (Rows x r)).hom
    (stdSpace (Fibre s.L ρ) (Rows x (r + 1)))
  obtain ⟨L,hs,hv,hj⟩ := T.transport s.units_for_tate (h.primitive σ₀) hg (s.arrowSpace r) V
  exact ⟨{
    T := Fibre s.L ρ
    decay := s.conjugate_decay D T h.skew ht hD
    V := V
    e := places s.L ρ
    β := AddMonoidHom.id _
    lattice := fun _ h => h
    onto := fun y hy => ⟨y,hy,rfl⟩
    reflects := fun _ h => h
    move := fun k => k
    action := fun _ _ => rfl
    Λ := L
    scales := hs
    jets := hj
    c := c' ^ Fintype.card (Cells x r)
    primitive := hv
    norm := by rw [norm_pow, hc, exp_log (norm_pos_iff.mpr (h.primitive σ))] }⟩

theorem eventually_transports_of_rankOne :
    ∀ᶠ x : ℕ in atTop, ∀ (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
      (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
      [WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ),
      s.RankOne M B g σ₀ c D →
      s.Transports M B g (fun σ => log ‖c σ‖) σ₀ (fun r => c σ₀ ^ Fintype.card (Cells x r)) := by
  filter_upwards [decay_range D] with x hx s M B g W σ₀ c h
  exact s.transports_of_rankOne M B g σ₀ c D h hx

end Colmez.ChosenBottom.Stage
