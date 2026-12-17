import SharedLean.Artin.Theta
import ColmezArithmetic.LineFields
import ColmezArithmetic.LineTheory

/-!
# Reflection from two different theta series

The theta inversion for a complex-valued character exchanges the
character with its contragredient. Its Mellin transform is needed on
the open strip alone. The values near zero are obtained by uniqueness.
-/
noncomputable section
open SharedLean.Artin SharedLean.CM NumberField
open scoped Classical
namespace Colmez

theorem oddGamma_analytic {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ oddGamma s := by
  have h : Differentiable ℂ (oddGamma⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (1 : ℂ))
  simpa only [inv_inv] using (h.analyticAt s).inv (inv_ne_zero (oddGamma_ne_zero hs))

theorem oddCompleted_analytic {L : ℂ → ℂ} (h : Differentiable ℂ L) (n : ℕ)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (oddCompleted n L) s :=
  ((oddGamma_analytic hs).pow n).mul (h.analyticAt s)

theorem equation_of_theta {D : ℝ} (hD : 0 < D) {n : ℕ}
    {L M : ℂ → ℂ} (hL : Differentiable ℂ L) (hM : Differentiable ℂ M)
    {f g : ℝ → ℂ} {ε : ℂ}
    (hm : ∀ z : ℂ, 0 < z.re → HasMellin f z (oddCompleted n M z))
    (hl : ∀ z : ℂ, 0 < z.re → HasMellin g z (oddCompleted n L z))
    (hi : ∀ t : ℝ, 0 < t → theta f (D * t)⁻¹ = ε * theta g t) :
    CompletedEquation n (Real.log D) ε L M := by
  have hr : AnalyticAt ℂ (fun s : ℂ => oddCompleted n L (1 - s)) 0 :=
    (oddCompleted_analytic hL n (s := 1 - 0) (by simp)).comp
      (analyticAt_const.sub analyticAt_id)
  have hx : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((1 / 2 - z) * Real.log D)) 0 :=
    ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).cexp
  apply germ_of_right (oddCompleted_analytic hM n (by simp)) (analyticAt_const.mul (hx.mul hr))
  intro s hs ht
  have hp : 0 < (1 - s).re := by simpa using ht
  simp only [Pi.mul_apply]
  rw [← (hm s hs).2, ← (hl (1 - s) hp).2]
  exact mellin_reflection hD hi s

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "c" => (conjugation K)

/-- The degree is that of the totally real base. The positive scale D
is measured by the Artin conductor of the induced character. -/
def LineTheta : Prop :=
  ∀ (x : G) (ρ : Representation ℂ (pairGroup c x) (Fin 1 → ℂ)),
    ρ ⟨(conjugation K).val, pair_contains c x⟩ = -1 →
    let χ := (pairGroup c x).indClassFun ρ.character
    let n := Module.finrank ℚ (lineField x)
    ∃ (L M : ℂ → ℂ) (D : ℝ) (ε : ℂ) (f g : ℝ → ℂ),
      Differentiable ℂ L ∧ Differentiable ℂ M ∧
      (∀ z : ℂ, 1 < z.re → L z = (arithmeticData K).artinExp χ z) ∧
      (∀ z : ℂ, 1 < z.re → M z = (arithmeticData K).artinExp (dual χ) z) ∧
      (∀ z : ℂ, z.re = 1 → L z ≠ 0) ∧
      0 < D ∧ conductor K χ = (Real.log D : ℂ) ∧ ε ≠ 0 ∧
      (∀ z : ℂ, 0 < z.re → HasMellin f z (oddCompleted n M z)) ∧
      (∀ z : ℂ, 0 < z.re → HasMellin g z (oddCompleted n L z)) ∧
      ∀ t : ℝ, 0 < t → theta f (D * t)⁻¹ = ε * theta g t

variable {K}
theorem LineTheta.toTheory (h : LineTheta K) : LineTheory K := by
  intro x ρ hρ
  obtain ⟨L, M, D, ε, f, g, hL, hM, eL, eM, hb, hD, hd, hε, hm, hl, hi⟩ := h x ρ hρ
  refine ⟨L, M, ε, fun z => (hL.analyticAt z).meromorphicAt, fun z => (hM.analyticAt z).meromorphicAt,
    eL, eM, fun z hz => ⟨hL.analyticAt z, hb z hz⟩, hε, ?_⟩
  rw [hd, ← lineField_degree]
  exact equation_of_theta hD hL hM hm hl hi

end Colmez
