import ColmezArithmetic.RankRowFixed
import ColmezArithmetic.RankPairClear

/-!
# Clearing coefficients while retaining level invariance

Cancellation transfers the level property from the compact sum to
the cleared sum. If the overall scalar vanishes, the compact sum is
already zero and the zero family works.
-/
noncomputable section
open New New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ)
    [Fact l.N.Prime] (ev : G.Evaluation) {T : ℕ → Type} [∀ j, Fintype (T j)]
    (d : ∀ j, T j → ∀ r, s.EdgeData r) (c : Fin (m x / 2) → ℂ)

set_option maxHeartbeats 1400000 in
theorem fixed_coefficients (h : a.FillingRoom x) (he : G.LevelEquivariant M B g σ₀ ev)
    (hv : ∀ i : Fin (m x / 2),
      G.VacuumExpansion ev i (fun t ↦ s.vacuumPair hx l hc (d i t) i) (c i)) :
    ∃ (w : (∀ i : Fin (m x / 2), T i) → ℂ) (z : ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (w t)‖ ≤
        ((l.p₀*l.p₁ : ℕ) : ℝ) ^ (3 * s.f * m x * rankMax x ^ 2)) ∧
      LiftSum.Fixed (s.upperEdge hx l hc M B g σ₀) (s.translatedSum hx l hc w (assemble d)) ∧
      G.tensorSum (G.pairTensor (G.evaluated ev)) = z • s.translatedSum hx l hc w (assemble d) := by
  obtain ⟨w,hw,hm,ht⟩ := G.tensor_of_vacua ev d c hv
  have hf := G.fixed_of_equivariant h M B g σ₀ ev he
  let z := (∏ i, c i) * (((((l.p₀*l.p₁)^s.f)^(rankMax x ^ 2) : ℕ) : ℂ)^(2*m x))⁻¹
  change _ = z • s.translatedSum hx l hc w (assemble d) at ht
  by_cases hz : z = 0
  · refine ⟨fun _ ↦ 0,0,fun _ ↦ isIntegral_zero,?_,?_,?_⟩
    · intro σ
      simp only [map_zero,norm_zero,Finset.sum_const_zero]
      positivity
    · intro b _
      simp [translatedSum]
    · rw [ht,hz,zero_smul,zero_smul]
  · refine ⟨w,z,hw,hm,?_,ht⟩
    intro b hb
    have ha := hf b hb
    rw [ht,map_smul] at ha
    exact smul_right_injective _ hz ha

end Colmez.ChosenBottom.Stage.GradedRow
