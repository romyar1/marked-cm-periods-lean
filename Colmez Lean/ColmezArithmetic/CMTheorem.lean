import ColmezArithmetic.EvaluationTower
import ColmezArithmetic.Main

/-!
# The period theorem and the stable height corollary, conditional on the inputs

The field of definition of the models, the auxiliary CM field for an
evaluation, and its Galois splitting field are separate parameters.
The average is imposed on the Faltings height function of the schemes.
-/
noncomputable section
open NumberField SharedLean.CM Finset Module
open scoped Real Classical ComplexOrder
namespace Colmez
variable {K : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]
local notation "G" => (K ≃ₐ[ℚ] K)

theorem split_total (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType K) :
    (total (splitType η Φ) : G → ℂ) = total (typeEquiv K η Φ).val := by
  symm
  unfold total
  refine sum_bij (fun g _ => g.toAlgHom) (fun _ hg => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hg).2⟩) ?_ ?_ ?_
  · intro g _ h _ he
    exact AlgEquiv.ext fun x => AlgHom.congr_fun he x
  · intro τ hτ
    let g := AlgEquiv.ofBijective τ (AlgHom.normal_bijective ℚ K K τ)
    exact ⟨g, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2⟩, rfl⟩
  · intro g _
    exact marked_preimage (fun g : G => g.toAlgHom) (fun (_ _ : G) => rfl) (splitType η Φ) g

omit [IsGalois ℚ K] in
theorem CMModel.dimension {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType K} (B : CMModel η Φ) :
    B.n = finrank ℚ (maximalRealSubfield K) := by
  have he := B.size
  rw [← finrank_mul_finrank ℚ (maximalRealSubfield K) K,
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K] at he
  omega

theorem vanishing_from_models (η : K →ₐ[ℚ] ℂ) (P Z : Functional G)
    (B : ∀ Φ : EmbeddingType K, CMModel η Φ) (hB : ∀ Φ, (B Φ).Periods P)
    (hz : Z 1 = deriv riemannZeta 0 / riemannZeta 0)
    (hyz : YuanZhangAverage Z (fun Φ => (B Φ).C.height)) :
    AverageZero (conjugation K) (discrepancy P Z) := by
  refine averageZero_of_height (conjugation K) P Z (conductor K) (conductor_one K)
    (heightOnTypes η (fun Φ => (B Φ).C.height)) ?_ (hyz.to_group η)
  intro S
  obtain ⟨Φ, rfl⟩ := (typeEquiv K η).surjective S
  have he := (B Φ).period_height (hB Φ)
  rw [CMModel.height, congrArg (Nat.cast : ℕ → ℝ) (B Φ).dimension, split_total] at he
  rw [heightOnTypes, Equiv.symm_apply_apply, genus_eq_real_degree, hz, trivial_log_derivative]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] at he
  exact he

/-- A single conditional statement for the period formula and the
height of every compatible CM model split by K, including nonnormal CM fields. -/
theorem period_and_height (ω : Qbar →ₐ[ℚ] ℂ) (j : K →ₐ[ℚ] Qbar)
    (P : AbsolutePeriod) (Z : ℂ → Functional G)
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0)
    (artin : ArithmeticArtinInputs (conjugation K) Z)
    (B : ∀ Φ : EmbeddingType K, CMModel (ω.comp j) Φ)
    (hB : ∀ Φ, (B Φ).Periods (periodOn P j))
    (hyz : YuanZhangAverage (Z 0) (fun Φ => (B Φ).C.height))
    (lifts : ∀ Φ : EmbeddingType K, ω.comp j ∈ Φ.val →
      ∃ d : EvaluationTower ω j Φ (AlgHom.id ℚ K), d.Line P) :
    PeriodFormula (conjugation K) (periodOn P j) (Z 0) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Φ : EmbeddingType E)
      (A : CMModel (ω.comp j) Φ), A.Periods (periodOn P j) →
      (A.height : ℂ) = -Z 0 (total (splitType (ω.comp j) Φ)) -
        conductor K (total (splitType (ω.comp j) Φ)) / 2) := by
  have hav := vanishing_from_models (ω.comp j) (periodOn P j) (Z 0) B hB hz hyz
  have h1 : periodOn P j 1 = Z 0 1 := hp.trans (hz.trans trivial_log_derivative).symm
  have hper : PeriodFormula (conjugation K) (periodOn P j) (Z 0) := by
    apply (period_iff_oneSign (conjugation K) _ _ h1 hav).mpr
    intro S hS
    obtain ⟨Φ, rfl⟩ := (typeEquiv K (ω.comp j)).surjective S
    have hΦ := (typeEquiv_mem_one K (ω.comp j) Φ).mp hS
    obtain ⟨d, hd⟩ := lifts Φ hΦ
    change 0 ≤ discrepancy _ _ (markedAt (ω.comp j) Φ)
    rw [markedAt_split]
    exact d.nonneg hΦ hd hz artin
  exact ⟨hper, fun _ _ _ _ _ A ha => A.height_of_formula ha hper⟩

end Colmez
