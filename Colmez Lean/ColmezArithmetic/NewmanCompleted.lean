import ColmezArithmetic.NewmanGamma
import ColmezArithmetic.NewmanArtin

/-!
# From the completed functional equation to the marked period criterion

For an odd irreducible character of degree n, write L for its finite
Artin function and M for the function of the dual character. Only the
germ of the completed functional equation at zero is needed. The
calculation derives regularity and nonvanishing of M at zero.
-/

noncomputable section
open Filter Topology NumberField SharedLean.CM
open scoped Real Classical

namespace Colmez

/-- The Artin equation for the dual, with μ the logarithm of the conductor
and ε the constant root number. -/
def CompletedEquation (n : ℕ) (μ ε : ℂ) (L M : ℂ → ℂ) : Prop :=
  oddCompleted n M =ᶠ[𝓝 0] fun s =>
    ε * (Complex.exp ((1 / 2 - s) * μ) * oddCompleted n L (1 - s))

theorem logDeriv_of_completed {n : ℕ} {μ ε : ℂ} {L M : ℂ → ℂ}
    (hε : ε ≠ 0) (hL : DifferentiableAt ℂ L 1) (hL1 : L 1 ≠ 0)
    (heq : CompletedEquation n μ ε L M) :
    DifferentiableAt ℂ M 0 ∧ M 0 ≠ 0 ∧
      logDeriv M 0 + μ = -logDeriv L 1 +
        n * ((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * π)) := by
  have h0 : 0 ≤ (0 : ℂ).re := by simp
  have h1 : 0 ≤ (1 : ℂ).re := by simp
  let f : ℂ → ℂ := fun s => Complex.exp ((1 / 2 - s) * μ)
  let r : ℂ → ℂ := fun s => 1 - s
  have hr : HasDerivAt r (-1) 0 := (hasDerivAt_id' (0 : ℂ)).const_sub 1
  have hr0 : r 0 = 1 := sub_zero _
  have hf : HasDerivAt f (f 0 * (-1 * μ)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).const_sub (1 / 2)).mul_const μ).cexp
  have hf0 : f 0 ≠ 0 := Complex.exp_ne_zero _
  have hlogf : logDeriv f 0 = -μ := by
    rw [logDeriv_apply, hf.deriv, mul_div_cancel_left₀ _ hf0, neg_one_mul]
  have hC : DifferentiableAt ℂ (oddCompleted n L) (r 0) := by
    rw [hr0]
    exact ((oddGamma_diff h1).pow n).mul hL
  have hC0 : (oddCompleted n L ∘ r) 0 ≠ 0 := by
    rw [Function.comp_apply, hr0]
    exact mul_ne_zero (pow_ne_zero _ (oddGamma_ne_zero h1)) hL1
  have hCr := hC.comp 0 hr.differentiableAt
  have hEq : oddCompleted n M =ᶠ[𝓝 0]
      (fun z => ε * (f * (oddCompleted n L ∘ r)) z) := heq
  have hM : DifferentiableAt ℂ (oddCompleted n M) 0 :=
    ((hf.differentiableAt.mul hCr).const_mul ε).congr_of_eventuallyEq hEq
  have hMn : oddCompleted n M 0 ≠ 0 := by
    rw [hEq.eq_of_nhds]
    exact mul_ne_zero hε (mul_ne_zero hf0 hC0)
  have hM0 : M 0 ≠ 0 := fun hz => hMn (by simp [oddCompleted, hz])
  have hdM : DifferentiableAt ℂ M 0 := by
    apply (hM.div ((oddGamma_diff h0).pow n)
      (pow_ne_zero n (oddGamma_ne_zero h0))).congr_of_eventuallyEq
    filter_upwards [(oddGamma_diff h0).continuousAt.eventually_ne (oddGamma_ne_zero h0)]
      with z hz
    exact (mul_div_cancel_left₀ (M z) (pow_ne_zero n hz)).symm
  refine ⟨hdM, hM0, ?_⟩
  have h := (logDeriv_congr_nhds hEq).eq_of_nhds
  rw [oddCompleted_logDeriv n h0 hdM hM0, logDeriv_const_mul _ _ hε,
    logDeriv_mul 0 hf0 hC0 hf.differentiableAt hCr, hlogf,
    logDeriv_comp hC hr.differentiableAt, hr.deriv, hr0,
    oddCompleted_logDeriv n h1 hL hL1] at h
  linear_combination h - (n : ℂ) * oddGamma_logDeriv_sum

variable {G : Type*} [Group G] [Fintype G] {D : FrobeniusData G}

/-- The analytic inputs are made for actual odd irreducible representations.
The dual function is needed only locally at zero. -/
def OddArtinInputs (c : Conjugation G) (hD : D.Normalizes)
    (Z : ℂ → Functional G) (μ : Functional G) : Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
    ρ.IsIrreducible → ρ c.val = -1 → ∃ (L M : ℂ → ℂ) (ε : ℂ),
      ArtinContinuation hD Z ρ L ∧ ε ≠ 0 ∧ CompletedEquation n (μ ρ.character) ε L M ∧
        Z 0 (dual ρ.character) = logDeriv M 0

variable {c : Conjugation G} {hD : D.Normalizes} {Z : ℂ → Functional G} {μ : Functional G}

theorem OddArtinInputs.functionalEquation (h : OddArtinInputs c hD Z μ) :
    OddFunctionalEquation c (Z 0) (Z 1) μ := by
  apply oddFunctionalEquation_of_irreducible
  intro n ρ hi ho
  obtain ⟨L, M, ε, hL, hε, hFE, hM⟩ := h n ρ hi ho
  obtain ⟨ha, hn⟩ := hL.boundary 1 rfl
  have hlog : Z 1 ρ.character = logDeriv L 1 := (hL.logarithmic 1 le_rfl).eq_of_nhds
  rw [hM, hlog]
  simpa using (logDeriv_of_completed hε ha.differentiableAt hn hFE).2.2

theorem OddArtinInputs.newman (h : OddArtinInputs c hD Z μ) (S : c.CMType) (τ : G) :
    NewmanEstimates D S.val τ Z := by
  refine newman_of_odd_artin hD c ?_ S τ
  intro n ρ hi ho
  obtain ⟨L, _, _, hL, _⟩ := h n ρ hi ho
  exact ⟨L, hL⟩

variable {K : Type} [Field K] [NumberField K] [IsCMField K] [IsGalois ℚ K]

/-- This deduction allows a separate auxiliary CM field for each fixed
type and imposes no common speed of convergence over the set of types. -/
theorem period_from_odd_artin (τ : K →ₐ[ℚ] ℂ)
    (P μ : Functional (K ≃ₐ[ℚ] K)) (Z : ℂ → Functional (K ≃ₐ[ℚ] K)) (H : Heights)
    (D : FrobeniusData (K ≃ₐ[ℚ] K))
    (hp : P 1 = (Real.log (2 * π) : ℂ))
    (hz : Z 0 1 = deriv riemannZeta 0 / riemannZeta 0) (hm : μ 1 = 0)
    (hnorm : D.Normalizes) (artin : OddArtinInputs (conjugation K) hnorm Z μ)
    (hc : InducedComparison τ P μ H)
    (h : (conjugation K).CMType → ℂ)
    (hcol : ∀ S : (conjugation K).CMType,
      h S - genus (K ≃ₐ[ℚ] K) * Real.log (2 * π) / 2 =
        -P (total S.val) - μ (total S.val) / 2)
    (hyz : (∑ S, h S) / (Fintype.card (conjugation K).CMType : ℂ) =
      -Z 0 (quadraticInd (conjugation K)) / 2 - μ (quadraticInd (conjugation K)) / 4)
    (images : ∀ Φ : EmbeddingType K, τ ∈ Φ.val → ∃ F : Overfield τ,
      Nonempty (ImageSequence (F.height H Φ) (rootDiscr F.L)
        (D.beta (typeEquiv K τ Φ).val (1 : K ≃ₐ[ℚ] K)))) :
    PeriodFormula (conjugation K) P (Z 0) := by
  exact period_from_newman τ P μ Z H D hp hz hm artin.functionalEquation hc h hcol hyz
    (fun Φ _ => artin.newman (typeEquiv K τ Φ) 1) images

end Colmez
