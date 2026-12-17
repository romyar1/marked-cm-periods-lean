import ColmezArithmetic.RankGluedTensor
import ColmezArithmetic.RankFixedCoefficients
import ColmezArithmetic.RankPairIdentities

/-!
# Constructing the upper tensor from local pair data

The input is entirely on the initial period and the individual
pairs. The same integral coefficient family produces the compact
sum for the seesaw and the translated tensor for the terminal
calculation. Its bound is uniform under complex embeddings.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] [Fact l.N.Prime]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)

local notation "G" => s.chosenRow hx l hc

set_option maxHeartbeats 2000000 in
theorem tensor_of_local_pairs
    (ev : (G).Evaluation) {T : ℕ → Type} [∀ i, Fintype (T i)]
    (z : ∀ i, T i → s.AuxVector) (C : Fin (m x / 2) → ℂ)
    (h₀ : s.InitialPeriodFormula hx l hc h)
    (hm : (G).Middle M B g σ₀ ((G).evaluated ev)) (hl : (G).Last M B g σ₀ ((G).evaluated ev))
    (he : (G).EvaluationEquivariant M B g σ₀ ev) (ha : (G).LevelEquivariant M B g σ₀ ev)
    (hv : ∀ i : Fin (m x / 2),
      (G).VacuumExpansion ev i (fun y ↦ s.vacuumPair hx l hc (s.auxVacua hx l hc c (z i y)) i) (C i)) :
    ∃ (T₀ : s.Tensor hx l hc M B g σ₀ c) (w : AuxChoice x T → ℂ),
      (∀ t, IsIntegral ℤ (w t)) ∧
      s.PairIdentities hx l hc h M B g σ₀ c T₀ ∧
      s.analyticTensor hx l hc M B g σ₀ c T₀ =
        s.translatedSum hx l hc w (s.selectedVacua hx l hc c z) := by
  obtain ⟨w,γ,hw,hσ,hf,hγ⟩ := (G).fixed_coefficients M B g σ₀ ev
    (fun i y ↦ s.auxVacua hx l hc c (z i y)) C h ha hv
  have hu := s.external_weighted hx l hc c z w
  let T₀ : s.Tensor hx l hc M B g σ₀ c :=
    { Z := AuxChoice x T
      external := inferInstance
      ψ := w
      δ := s.externalShifts hx l hc z
      fixed := by rw [hu]; exact hf
      coefficients := fun ρ ↦ hσ ρ.toRingHom }
  have ht : s.analyticTensor hx l hc M B g σ₀ c T₀ =
      s.translatedSum hx l hc w (s.selectedVacua hx l hc c z) := hu
  refine ⟨T₀,w,hw,⟨h₀,ev,γ,hm,hl,he,?_⟩,ht⟩
  rw [ht]
  exact hγ

end Colmez.ChosenBottom.Stage
