import ColmezArithmetic.HeckeLines
import ColmezArithmetic.LineModulus

/-!
# The abelian input over the totally real fixed fields

The induced conductor scale and Euler coefficients are now theorems.
Only the one-dimensional arithmetic and theta data over the real
base occur in this formulation.
-/
noncomputable section
open NumberField Finset Module IntermediateField SharedLean.Artin SharedLean.CM
open scoped Classical ComplexConjugate
namespace Colmez
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]

section
variable [Algebra F K]

def TotallyOddLine (χ : (K ≃ₐ[F] K) →* ℂ) : Prop :=
  ∀ τ : K →+* ℂ, ∃ g : K ≃ₐ[F] K, (∀ z, τ (g z) = star (τ z)) ∧ χ g = -1

omit [NumberField F] in
theorem TotallyOddLine.nontrivial {χ : (K ≃ₐ[F] K) →* ℂ} (h : TotallyOddLine χ) :
    ∃ σ, χ σ ≠ 1 := by
  obtain ⟨g,_,hg⟩ := h (Classical.arbitrary (K →+* ℂ))
  exact ⟨g,by rw [hg]; norm_num⟩

end

def AbelianTheta (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] : Prop :=
  ∀ χ : (K ≃ₐ[F] K) →* ℂ, TotallyOddLine χ →
    ∃ (m : Ideal (𝓞 F)) (ψ : Ideal (𝓞 F) →* ℂ) (L : ℂ → ℂ) (f : ℝ → ℂ) (ε : ℂ),
      HasConductor χ m ∧ HasLocalValues χ ψ ∧ IdealSeries ψ L ∧ ‖ε‖ = 1 ∧
      (∀ z : ℂ, 0 < z.re → HasMellin f z (oddCompleted (finrank ℚ F) L z)) ∧
      ∀ t : ℝ, 0 < t → theta f (lineScale m * t)⁻¹ = ε * conj (theta f t)

variable [IsGalois ℚ K]

theorem line_scale_conductor (H : Subgroup (K ≃ₐ[ℚ] K)) (χ : H →* ℂ)
    {m : Ideal (𝓞 (fixedField H))} (hm : HasConductor (relativeLine H χ) m) :
    conductor K (H.indClassFun χ) = (Real.log (lineScale m) : ℂ) := by
  have : IsGalois (fixedField H) K := .tower_top_of_isGalois ℚ _ _
  rw [conductor_induction, hm.log_norm, lineScale, ← Nat.cast_natAbs,
    Real.log_mul (discr_abs_pos _).ne' (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hm.1)),
    Complex.ofReal_add]

variable [IsCMField K]
local notation "c" => (conjugation K)

omit [IsGalois ℚ K] in
theorem relativeLine_totallyOdd (x : K ≃ₐ[ℚ] K) (χ : pairGroup c x →* ℂ)
    (h : χ ⟨(conjugation K).val, pair_contains c x⟩ = -1) :
    TotallyOddLine (relativeLine (pairGroup c x) χ) := by
  intro τ
  let y : pairGroup c x := ⟨(conjugation K).val,pair_contains c x⟩
  refine ⟨subgroupEquivAlgEquiv _ y, ?_, ?_⟩
  · exact fun z => IsCMField.complexEmbedding_complexConj K τ z
  · simpa only [relativeLine, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using h

theorem heckeLines_of_abelian (h : ∀ x : K ≃ₐ[ℚ] K, AbelianTheta (lineField x) K) :
    HeckeLines K := by
  intro x χ hχ
  obtain ⟨m,ψ,L,f,ε,hm,hv,hL,hε,hf,he⟩ := h x _ (relativeLine_totallyOdd x χ hχ)
  exact ⟨m,ψ,L,f,ε,hm.1,hv,hL,line_scale_conductor _ χ hm,hε,hf,he⟩

end Colmez
