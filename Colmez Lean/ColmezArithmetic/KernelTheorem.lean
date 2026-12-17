import ColmezArithmetic.StageKernels

/-!
# The two formulas from theta-kernel data

The geometric construction at a varying stage is independent of the
abelian scheme chosen for the fixed type. The comparison between the
two schemes uses the single-pair formulas and the common period.
-/
noncomputable section
open New NumberField SharedLean.CM Filter
open scoped Real Classical ComplexOrder
namespace Colmez
namespace ChosenBottom
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {P : AbsolutePeriod}

/-- Use the Weil data constructed from the different and the fixed
imaginary element, and the characters of the two auxiliary levels.
The original type and mark remain fixed as the stage varies. -/
def Kernels (a : ChosenBottom S ((ω.comp j).comp τ)) (P : AbsolutePeriod) (c : ℕ → ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ (hx : 8 ≤ x) (hc : Scales.D x * Scales.A x = Scales.T x)
    (s : a.Stage x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field),
    letI : WeilData s.L := s.weil.some.data
    ∃ (d : s.LevelsData l) (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock),
      B.Symbols (periodOn P M.ι) ∧ Nonempty (s.KernelImages hx l hc d M B g (a.imageBudget c))

theorem images_of_kernels (A : CMModel (ω.comp j) S)
    {c : ℕ → ℝ} (h : a.Kernels P c) : a.UpperImages A P c := by
  filter_upwards [h] with x hi hx hc s l M
  let : WeilData s.L := s.weil.some.data
  obtain ⟨d, B, g, hb, ⟨w⟩⟩ := hi hx hc s l M
  exact ⟨d, B, g, hb, ⟨s.kernel_images hx l hc d M B g (a.imageBudget c) A w⟩⟩

end ChosenBottom

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

/-- Reduction to a single source-fibre expansion, integral smooth
charts and the source gauge and adapted terminal data. -/
theorem period_and_height_of_kernels (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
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
      ∃ c : ℕ → ℝ, ChosenBottom.Kernels (ω := ω) (j := j) (τ := AlgHom.id ℚ K) b P c) :
    PeriodFormula (conjugation K) (periodOn P j) (Z 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (T : EmbeddingType L)
      (A : CMModel (ω.comp j) T), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -Z 0 (total (splitType (ω.comp j) T)) -
        conductor K (total (splitType (ω.comp j) T)) / 2) := by
  apply period_and_height_of_images ω j P Z hp hz artin B hB hyz windows
  intro T ht b
  obtain ⟨c, hc⟩ := input T ht b
  exact ⟨c, ChosenBottom.images_of_kernels (B T) hc⟩

end Colmez
