import ColmezArithmetic.StageImages
import ColmezArithmetic.StageTheorem

/-!
# The period and height formulas from the raw images

Choose the arithmetic progression, the Gaussian generators and an
integral equivariant branch before requesting the adelic functions.
Only the fixed-prime disc allowances have to be uniform in the tower.
-/
noncomputable section
open NumberField SharedLean.CM Filter
open scoped Real Classical ComplexOrder
namespace Colmez
namespace ChosenBottom
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)}
    {P : AbsolutePeriod}

def imageBudget (a : ChosenBottom S ((ω.comp j).comp τ)) (c : ℕ → ℝ) : Budget a where
  n := 150
  large := by decide
  c p := max 0 (c p)
  fixed _ _ := le_max_left _ _
  C := max 1800 (max (6 + fixedConstant a.Q.primeFactors (fun p => max 0 (c p)))
    (Fintype.card (InfinitePlace a.F) * (a.Q : ℝ)))
  minimum := le_trans (by norm_num : (80 : ℝ) ≤ 1800) (le_max_left _ _)
  loss := le_trans (le_max_left _ _) (le_max_right _ _)
  degree := le_trans (le_max_right _ _) (le_max_right _ _)

namespace Stage
variable {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)
    (hc : Scales.D x * Scales.A x = T x)

def branch (hc : Scales.D x * Scales.A x = T x) : s.Branch hx l :=
  (s.exists_common_branch hx l hc).choose

theorem covariance : (s.diagram hx).Equivariant (s.lastRow hx) (s.branch hx l hc).B :=
  (s.exists_common_branch hx l hc).choose_spec.1

theorem branch_bound (d : s.LevelsData l) : s.ClassBound hx l d (s.branch hx l hc) :=
  (s.exists_common_branch hx l hc).choose_spec.2 d

end Stage

variable [IsGalois ℚ K]

/-- The remaining image construction on the chosen marked tower.
All bounds and identities concern a common family of functions.
In particular no determinant, sign bound or limit is an input. -/
def UpperImages (a : ChosenBottom S ((ω.comp j).comp τ))
    (A : CMModel (ω.comp j) S) (P : AbsolutePeriod) (c : ℕ → ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : Scales.D x * Scales.A x = T x)
    (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    ∃ (d : s.LevelsData l) (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock),
      B.Symbols (periodOn P M.ι) ∧
        Nonempty (s.Images hx l d (s.branch hx l hc) M B g A (a.imageBudget c))

variable [IsCMField E]

theorem evaluation_of_images (A : CMModel (ω.comp j) S)
    (ha : A.Symbols (periodOn P j)) {c : ℕ → ℝ} (h : a.UpperImages A P c) :
    a.Evaluation A P (a.imageBudget c) := by
  let D := a.imageBudget c
  have hd : 150 ≤ D.n := le_rfl
  have hC : 1800 ≤ D.C := le_max_left _ _
  filter_upwards [h, Stage.eventually_localRange a.Q, Stage.eventually_half a,
    Stage.smallDiagram D hd, Stage.source_bound D hC, Stage.primitiveEdges A D ha]
    with x hi hr hf hdiag hs he hx s l M
  obtain ⟨d, B, g, hb, ⟨w⟩⟩ := hi hx hr.count s l M
  refine ⟨B, g, hb, ?_⟩
  exact s.columns_of_images hx l d (s.branch hx l hr.count) M B g A D w
    (s.branch_bound hx l hr.count d) hr (hf s l) (hdiag s hx l) (hs s)
    (he s hx l M B g w.vacuum hb w.mean)

end ChosenBottom

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

/-- Simultaneous reduction to the geometric, analytic and automorphic
inputs, with the rank and local statements made before stacking. -/
theorem period_and_height_of_images (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (Z : ℂ → Functional G)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    (B : ∀ T : EmbeddingType K, CMModel (ω.comp j) T)
    (hB : ∀ T, (B T).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (Z 0) (fun T => (B T).C.height))
    (windows : ∀ T : EmbeddingType K, ∀ b : ChosenBottom T (ω.comp j),
      Scales.SplitWindow (New.galoisClosureC b.F))
    (input : ∀ T : EmbeddingType K, ω.comp j ∈ T.val → ∀ b : ChosenBottom T (ω.comp j),
      ∃ c : ℕ → ℝ, ChosenBottom.UpperImages (τ := AlgHom.id ℚ K) b (B T) P c) :
    PeriodFormula (conjugation K) (periodOn P j) (Z 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -Z 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  apply period_and_height_of_stages ω j P Z hp hz artin B hB hyz windows
  intro T ht b
  obtain ⟨c, hc⟩ := input T ht b
  exact ⟨_, ChosenBottom.evaluation_of_images (B T) (hB T) hc⟩

end Colmez
