import ColmezArithmetic.StageBessel

/-!
# The period estimate from the initial geometric comparison

First choose the real systems matching the discrete series, then prove
admissibility for that same choice. The class count, scaled mass and
Siegel inequalities enter through this admissibility proof.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x)
    [W : WeilData s.L] (u : s.ScalarAction hx l hc) (ha : ArchSize a.Q x)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)

set_option maxHeartbeats 1800000 in
theorem kernel_of_initial (hr : a.SkewRoom x)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)) (hi : W.α⁻¹.val ∈ Ô s.L)
    (q : s.InitialData hx l hc h u ha C) :
    Nonempty (s.KernelPairing hx l hc u ha C) := by
  obtain ⟨Y,F,hq⟩ := q
  obtain ⟨B,hB⟩ := s.exists_realType hx l hc h Y F
  obtain ⟨r⟩ := hq B hB
  have := s.fillingData_admissible hx l hc h hr hj hi Y F B hB
  exact ⟨s.pairing_of_frame hx l hc Y ha r.η F r.t₀ r.g (s.fillingData hx l hc h B)
    r.frame r.coords rfl (s.fillingData_mem hx l hc h B) r.compact r.nonzero rfl r.column
    u C r.z r.comparison⟩

end Colmez.ChosenBottom.Stage
