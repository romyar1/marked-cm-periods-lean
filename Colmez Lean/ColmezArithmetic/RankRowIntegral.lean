import ColmezArithmetic.RankRowUpper

/-!
# Comparing the marked theta chain with the prescribed tensor integral

The coefficient identity is unrestricted in the finite tuple.
Only the subsequent finite tensor sum is taken over the compact
cosets. The scalar absorbs the tensor normalization and the inverse
of the nonzero algebraic multiplier in the branching map.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (ha : ArchSize a.Q x)
    (u : s.ScalarAction hx l hc) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ₀ c)

local notation "C" => s.integral hx l hc M B g σ₀ c T₀
local notation "v" => s.analyticTensor hx l hc M B g σ₀ c T₀

namespace GradedRow
variable {s hx l hc} (G : s.GradedRow hx l hc)
private theorem compare_scaled {U V W Z : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W] [AddCommMonoid Z] [Module ℂ Z]
    (e : W →ₗ[ℂ] Z) (F : V →ₗ[ℂ] U →ₗ[ℂ] W) (φ : U) (y v' : V) (a' z b : ℂ) (t : Z)
    (hy : y = z • v') (ht : t = b • e (F v' φ)) (hb : b ≠ 0) :
    a' • (e.comp (F y)) φ = (a' * z * b⁻¹) • t := by
  rw [ht, LinearMap.comp_apply, hy, map_smul, LinearMap.smul_apply, map_smul, smul_smul,
    smul_smul, inv_mul_cancel_right₀ hb]


set_option maxHeartbeats 1300000 in
theorem integral_restriction (φ : s.Source hx l hc) :
    C φ = s.branchScalar hx l hc • (G.terminalMap ha (G.upperRestriction ha M B g σ₀ v φ)) := by
  funext p
  rw [s.integral_upperLifted hx l hc M B g σ₀ c T₀]
  exact congrArg (s.branchScalar hx l hc • ·)
    (G.restricted_read ha (s.upperLifted hx l hc M B g σ₀ v φ) p).symm

set_option maxHeartbeats 1500000 in
theorem comparison_integral (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ)
    (g₀ : GInf s.L (s.initialSign G.Y)) (d : G.Tuples → s.ChainData hx)
    (hs : G.SplitZero u t₀) (ht : G.TopCoefficient t₀ M B g σ₀ d)
    {z : ℂ} (hd : G.tensorSum d = z • v) :
    s.EndpointComparison hx l hc u ha C G.Y G.initial G.compact t₀ g₀ := by
  obtain ⟨a₀,he⟩ := G.comparison_sum ha u t₀ g₀ d (G.upperRestriction ha M B g σ₀)
    hs (G.pairing_of_coefficient ha t₀ M B g σ₀ d ht)
  refine ⟨a₀ * z * (s.branchScalar hx l hc)⁻¹, fun φ hφ ↦ (he φ hφ).trans ?_⟩
  exact compare_scaled (G.terminalMap ha) (G.upperRestriction ha M B g σ₀) φ (G.tensorSum d)
    v a₀ z (s.branchScalar hx l hc) (C φ) hd (G.integral_restriction ha M B g σ₀ c T₀ φ)
    (s.branchScalar_ne_zero hx l hc)

end GradedRow

set_option maxHeartbeats 1600000 in
def RowIdentities : Prop :=
  let G := s.chosenRow hx l hc
  ∀ B₀ (hB : s.RealType hx l G.Y G.initial B₀), (s.fillingData hx l hc h B₀).IsAdmissible →
    ∃ (q : s.StandardPeriod hx l hc h G.Y G.initial (s.latticeScale hx l hc 0) B₀ hB G.initialPoint)
      (d : G.Tuples → s.ChainData hx) (z : ℂ),
        G.SplitZero u q.t₀ ∧ G.TopCoefficient q.t₀ M B g σ₀ d ∧ G.tensorSum d = z • v

set_option maxHeartbeats 1800000 in
theorem standard_of_row_identities (p : s.RowIdentities hx l hc h u M B g σ₀ c T₀) :
    s.StandardInput hx l hc h u ha C := by
  apply s.standard_of_row hx l hc h u ha
  intro B₀ hB hadm
  obtain ⟨q,d,z,hs,ht,hd⟩ := p B₀ hB hadm
  exact ⟨q,(s.chosenRow hx l hc).comparison_integral ha u M B g σ₀ c T₀ q.t₀ q.g d hs ht hd⟩

end Colmez.ChosenBottom.Stage
