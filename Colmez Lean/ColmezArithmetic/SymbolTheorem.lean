import ColmezArithmetic.CMTheorem
import ColmezArithmetic.Symbol

/-!
# The main deduction using one period symbol per mark

The field and generator chosen to compute a component are immaterial
once compatible comparison symbols are given. We do not prescribe any
separate degree or period-height identity.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
    [IsCMField E]

theorem CMModel.component_of_symbol {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)
    {P : Functional (K ≃ₐ[ℚ] K)} {i : Fin B.n} (h : B.HasSymbol P i) :
    ComponentIdentity P (conductor K) (marked (splitType η Φ) (B.τ i))
      (B.C.part B.D i) (rootDiscr E) := by
  obtain ⟨b, _, _, hb⟩ := h
  exact (b.split hb).component (B.mark i)

/-- Independence for a fixed mark, allowing unrelated fields of definition. -/
theorem CMModel.part_eq {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B D : CMModel η Φ)
    {P : Functional (K ≃ₐ[ℚ] K)} {i : Fin B.n} {j : Fin D.n}
    (he : B.τ i = D.τ j) (h : B.HasSymbol P i) (h' : D.HasSymbol P j) :
    B.C.part B.D i = D.C.part D.D j := by
  have hc := B.component_of_symbol h
  rw [he] at hc
  apply Complex.ofReal_injective
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (hc.trans (D.component_of_symbol h').symm)

theorem CMModel.height_eq {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B D : CMModel η Φ)
    {P : Functional (K ≃ₐ[ℚ] K)} (h : B.Symbols P) (h' : D.Symbols P) :
    B.height = D.height := by
  exact Complex.ofReal_injective
    ((B.period_height (B.periods P h)).trans (D.period_height (D.periods P h')).symm)

variable {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {Φ : EmbeddingType E}
  {τ : E →ₐ[ℚ] K}

def EvaluationTower.Symbol (d : EvaluationTower ω j Φ τ) (P : AbsolutePeriod) :=
  d.model.HasSymbol (periodOn P d.ι) d.i

omit [IsCMField E] in
theorem EvaluationTower.line_of_symbol (d : EvaluationTower ω j Φ τ)
    {P : AbsolutePeriod} (h : d.Symbol P) : d.Line P := by
  obtain ⟨b, _, _, hb⟩ := h
  exact ⟨b.split hb⟩

variable [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

/-- The sign estimate at any chosen component of a possibly nonnormal type. -/
theorem EvaluationTower.sign_of_symbol (B : CMModel (ω.comp j) Φ) (i : Fin B.n)
    (d : EvaluationTower ω j Φ (B.τ i)) {P : AbsolutePeriod} {Z : ℂ → Functional G}
    (h : d.Symbol P) (hB : B.HasSymbol (periodOn P j) i)
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z) :
    threshold (Z 1) (marked (splitType (ω.comp j) Φ) (B.τ i)) (rootDiscr E) ≤
      2 * (B.C.part B.D i : ℂ) := by
  obtain ⟨b, _, _, hb⟩ := hB
  exact d.sign (B.mark i) (d.line_of_symbol h) hz artin (b.split hb)

theorem period_and_height_of_symbols (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (Z : ℂ → Functional G)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    (B : ∀ S : EmbeddingType K, CMModel (ω.comp j) S)
    (hB : ∀ S, (B S).Symbols (periodOn P j))
    (hyz : YuanZhangAverage (Z 0) (fun S => (B S).C.height))
    (lifts : ∀ S : EmbeddingType K, ω.comp j ∈ S.val →
      ∃ d : EvaluationTower ω j S (AlgHom.id ℚ K), d.Symbol P) :
    PeriodFormula (conjugation K) (periodOn P j) (Z 0) ∧
    (∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (S : EmbeddingType L)
      (A : CMModel (ω.comp j) S), A.Symbols (periodOn P j) →
      (A.height : ℂ) = -Z 0 (total (splitType (ω.comp j) S)) -
        conductor K (total (splitType (ω.comp j) S)) / 2) := by
  have hl : ∀ S : EmbeddingType K, ω.comp j ∈ S.val →
      ∃ d : EvaluationTower ω j S (AlgHom.id ℚ K), d.Line P := by
    intro S h
    obtain ⟨d, hd⟩ := lifts S h
    exact ⟨d, d.line_of_symbol hd⟩
  obtain ⟨hf, hg⟩ := period_and_height ω j P Z hp hz artin B
    (fun S => (B S).periods _ (hB S)) hyz hl
  exact ⟨hf, fun L _ _ _ S A h => hg L S A (A.periods _ h)⟩

end Colmez
