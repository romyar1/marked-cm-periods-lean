import ColmezArithmetic.LogDerivative

/-!
# Classical Artin inputs without a prescribed logarithmic derivative

Both Euler expansions are determined by arithmetic Frobenius on inertia
invariants. Regularity at zero for the dual is obtained by reflection.
The linear functional Z is constructed from the Euler series.
-/
noncomputable section
open NumberField SharedLean.CM
namespace Colmez

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)

/-- Values at poles are immaterial. On regular branches, meromorphic
continuation fixes the functional uniquely. -/
def artinZ : ℂ → Functional G := (arithmeticData K).Z

omit [IsCMField K] in
theorem artinZ_trivial : artinZ K 0 1 = deriv riemannZeta 0 / riemannZeta 0 :=
  (arithmeticData K).zero_trivial

/-- Classical continuation, nonvanishing and functional equation for
an odd irreducible Artin function and its dual. -/
def ArtinTheory : Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
    ρ.IsIrreducible → ρ (conjugation K).val = -1 →
    ∃ (L M : ℂ → ℂ) (ε : ℂ),
      Meromorphic L ∧ Meromorphic M ∧
      (∀ z : ℂ, 1 < z.re → L z = (arithmeticData K).artinExp ρ.character z) ∧
      (∀ z : ℂ, 1 < z.re → M z = (arithmeticData K).artinExp (dual ρ.character) z) ∧
      (∀ z : ℂ, z.re = 1 → AnalyticAt ℂ L z ∧ L z ≠ 0) ∧
      ε ≠ 0 ∧ CompletedEquation n (artinLogConductor ρ) ε L M

theorem ArtinTheory.inputs (h : ArtinTheory K) :
    ArithmeticArtinInputs (conjugation K) (artinZ K) := by
  intro n ρ hi ho
  obtain ⟨L, M, ε, hL, hM, eL, eM, hb, hε, hfe⟩ := h n ρ hi ho
  obtain ⟨ha, hn⟩ := hb 1 rfl
  obtain ⟨hd, hm, _⟩ := logDeriv_of_completed hε ha.differentiableAt hn hfe
  exact ⟨L, M, ε, FrobeniusData.continuation_of_euler (arithmeticData_normalizes K)
    hL eL hb, hε, hfe,
    (FrobeniusData.regular_log hM eM (regular_of_differentiable hM hd) hm).value⟩

end Colmez
