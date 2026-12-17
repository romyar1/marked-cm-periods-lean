import ColmezArithmetic.LineConjugate

/-!
# A single ideal character and a single theta series for each odd line

The dual function is obtained by conjugation. In particular the
inducing character need not have order two. The scale here is the
absolute discriminant of the fixed field times the norm of the
finite conductor.
-/
noncomputable section
open SharedLean.Artin SharedLean.CM NumberField IntermediateField
open scoped ComplexConjugate Classical
namespace Colmez

def lineScale {F : Type} [Field F] [NumberField F] (m : Ideal (𝓞 F)) : ℝ :=
  ((|NumberField.discr F| : ℤ) : ℝ) * (m.absNorm : ℝ)

theorem lineScale_pos {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) : 0 < lineScale m :=
  mul_pos (Int.cast_pos.mpr (abs_pos.mpr (NumberField.discr_ne_zero F)))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hm)))

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "c" => (conjugation K)

def HeckeLines : Prop :=
  ∀ (x : G) (χ : pairGroup c x →* ℂ), χ ⟨(conjugation K).val, pair_contains c x⟩ = -1 →
    ∃ (m : Ideal (𝓞 (lineField x))) (ψ : Ideal (𝓞 (lineField x)) →* ℂ)
      (L : ℂ → ℂ) (f : ℝ → ℂ) (ε : ℂ),
      m ≠ ⊥ ∧ HasLocalValues (relativeLine _ χ) ψ ∧ IdealSeries ψ L ∧
      conductor K ((pairGroup c x).indClassFun χ) = (Real.log (lineScale m) : ℂ) ∧
      ‖ε‖ = 1 ∧
      (∀ z : ℂ, 0 < z.re → HasMellin f z (oddCompleted (Module.finrank ℚ (lineField x)) L z)) ∧
      ∀ t : ℝ, 0 < t → theta f (lineScale m * t)⁻¹ = ε * conj (theta f t)

variable {K}
set_option maxHeartbeats 900000 in
theorem HeckeLines.toTheta (h : HeckeLines K) : LineTheta K := by
  intro x ρ hρ
  let χ := lineCharacter ρ
  obtain ⟨m,ψ,L,f,ε,hm,hv,hL,hd,hε,hf,he⟩ := h x χ (lineCharacter_odd ρ hρ)
  have hh := induced_product (pairGroup c x) χ hv hL
  refine ⟨L,reflected L,lineScale m,conj ε,fun t => conj (f t),f,
    hL.1,reflected_diff hL.1,hh,?_,fun z hz => hL.2.1 z hz.ge,lineScale_pos hm,hd,?_,?_,hf,
    inversion_conjugate he⟩
  · intro z hz
    change reflected L z = (arithmeticData K).artinExp (dual ((pairGroup c x).indClassFun χ)) z
    rw [FrobeniusData.artinExp_dual _ (dual_ind_conj _ χ)]
    exact congrArg conj (hh (conj z) hz)
  · have hn : ε ≠ 0 := fun h => by simp [h] at hε
    simpa using hn
  · intro z hz
    rw [← reflected_completed]
    exact mellin_conjugate (hf (conj z) hz)

end Colmez
