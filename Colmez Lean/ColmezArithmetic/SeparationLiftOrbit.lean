import ColmezArithmetic.SeparationVacuumTransports
import ColmezArithmetic.ShortAlgebraic

/-!
# Algebraicity of every iterated Schur summand

For every complex automorphism the rank-one comparison supplies the
Schur estimate at the restricted embedding. The costs take only
finitely many values. The resulting bounded orbits force each
coefficient of each intermediate Weyl vector to be algebraic.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    [W : WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A₀ : CMModel (ω.comp j) S) (D₀ : Budget a) (σ₀ : B.L →+* ℂ)
    (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)
    (h : s.RankOne M B g σ₀ c D) (hD : DecayRange a D x)

def tensorPowers (_s : a.Stage x) (z : ℂ) (r : ℕ) := z ^ Fintype.card (Cells x r)

include h hD in
set_option maxHeartbeats 800000 in
theorem transport_at (ρ : ℂ ≃+* ℂ) (r : ℕ) :
    let σ := (ρ : ℂ →+* ℂ).comp σ₀
    Nonempty (s.JetTransport M B g σ₀ σ ρ r (s.tensorPowers (c σ₀) r) (log ‖c σ‖)) := by
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  obtain ⟨T,ht,c',hc,hg⟩ := h.conjugate ρ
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

variable (U : s.Route) (ξ : s.Input hx 0 → ℂ)
    (hξ : ∀ ρ : ℂ ≃+* ℂ, weylNormSq (ρ ∘ ξ) ≤ s.rawShort)

include h hD hξ A₀ D₀ in
set_option maxHeartbeats 1000000 in
theorem iterate_orbit (r : ℕ) (hr : r ≤ m x) :
    ∃ b : ℝ, ∀ ρ : ℂ ≃+* ℂ, √(weylNormSq (ρ ∘ s.iterate hx l d b₀ u M B g σ₀
      (s.tensorPowers (c σ₀)) U ξ r)) ≤ b := by
  induction r with
  | zero => exact ⟨√s.rawShort,fun ρ => sqrt_le_sqrt (hξ ρ)⟩
  | succ r ih =>
    obtain ⟨b,hb⟩ := ih (Nat.le_of_succ_le hr)
    let v := fun σ => log ‖c σ‖
    let bound (σ : B.L →+* ℂ) := exp (s.edgeCost hx l M B g A₀ D₀ v σ r / 2) * b
    obtain ⟨b',hb'⟩ := (Set.finite_range bound).bddAbove
    refine ⟨b',fun ρ => ?_⟩
    rw [iterate, dite_eq_left (show r < m x from hr)]
    let σ := (ρ : ℂ →+* ℂ).comp σ₀
    have J := s.transport_at M B g σ₀ c D h hD ρ r
    refine (s.advance_bound hx l d b₀ u M B g A₀ D₀ v hr J.some _ _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hb ρ) (exp_pos _).le).trans (hb' ⟨σ,rfl⟩)

include h hD hξ A₀ D₀ in
theorem iterate_algebraic (r : ℕ) (hr : r ≤ m x) (i : s.Input hx r) :
    IsAlgebraic ℚ (s.iterate hx l d b₀ u M B g σ₀ (s.tensorPowers (c σ₀)) U ξ r i) := by
  obtain ⟨b,hb⟩ := s.iterate_orbit hx l d b₀ u M B g A₀ D₀ σ₀ c D h hD U ξ hξ r hr
  apply Short.algebraic_weyl (B := b ^ 2) _ i
  intro ρ
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) (hb ρ) 2
  rwa [sq_sqrt (weylNormSq_nonneg _)] at hs

end Colmez.ChosenBottom.Stage
