import ColmezArithmetic.RankPairTop
import ColmezArithmetic.RankPairFixed
import ColmezArithmetic.RankRowIntegral

/-!
# The marked seesaw comparison from local two-edge evaluations

A single evaluation for each pair is used before restricting the
finite points, for the split action, and for summation over principal
cosets. Neither the evaluated tensors nor the scalar relating their
sum to the specified external tensor depend on the starting vector,
its real Bessel type, or the terminal test.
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
    (h : a.FillingRoom x) [WeilData s.L] (ha : ArchSize a.Q x)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ₀ c)

local notation "C" => s.integral hx l hc M B g σ₀ c T₀
local notation "v" => s.analyticTensor hx l hc M B g σ₀ c T₀

def InitialPeriodFormula : Prop :=
  let G := s.chosenRow hx l hc
  ∀ B₀ (hB : s.RealType hx l G.Y G.initial B₀), (s.fillingData hx l hc h B₀).IsAdmissible →
    Nonempty (s.StandardPeriod hx l hc h G.Y G.initial (s.latticeScale hx l hc 0) B₀ hB G.initialPoint)

def PairIdentities : Prop :=
  let G := s.chosenRow hx l hc
  s.InitialPeriodFormula hx l hc h ∧
    ∃ (ev : G.Evaluation) (z : ℂ),
      G.Middle M B g σ₀ (G.evaluated ev) ∧ G.Last M B g σ₀ (G.evaluated ev) ∧
      G.EvaluationEquivariant M B g σ₀ ev ∧ G.tensorSum (G.pairTensor (G.evaluated ev)) = z • v

set_option maxHeartbeats 1400000 in
theorem rows_of_pair_identities (p : s.PairIdentities hx l hc h M B g σ₀ c T₀) :
    s.RowIdentities hx l hc h (s.action hx l hc) M B g σ₀ c T₀ := by
  let G := s.chosenRow hx l hc
  obtain ⟨h₀,ev,z,hm,hl,he,ht⟩ := p
  intro B₀ hB hadm
  obtain ⟨q⟩ := h₀ B₀ hB hadm
  refine ⟨q,G.pairTensor (G.evaluated ev),z,?_,?_,ht⟩
  · exact G.split_of_pairs M B g σ₀ (G.evaluated ev) q.t₀ hm
      (G.outgoing_of_evaluation M B g σ₀ ev he)
  · exact G.top_of_pairs M B g σ₀ (G.evaluated ev) q.t₀ hm hl

theorem standard_of_pair_identities (p : s.PairIdentities hx l hc h M B g σ₀ c T₀) :
    s.StandardInput hx l hc h (s.action hx l hc) ha C :=
  s.standard_of_row_identities hx l hc h ha (s.action hx l hc) M B g σ₀ c T₀
    (s.rows_of_pair_identities hx l hc h M B g σ₀ c T₀ p)

end Colmez.ChosenBottom.Stage
