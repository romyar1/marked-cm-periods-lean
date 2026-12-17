import ColmezArithmetic.QuadraticSeries

/-!
# From the real Hecke formula to the complex average

Only the ordinary logarithmic derivative of the quadratic ideal
series occurs in the real statement. Nonvanishing at zero is deduced
from the theta inversion and nonvanishing at one.
-/
noncomputable section
open SharedLean.CM SharedLean.Artin NumberField IntermediateField Module
open scoped Classical ComplexConjugate
namespace Colmez
variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation "H" => (Subgroup.zpowers (Conjugation.val (conjugation K)))

abbrev quadraticBase := fixedField (Subgroup.zpowers (conjugation K).val)

theorem quadraticBase_real : IsTotallyReal (quadraticBase K) :=
  (isTotallyReal_iff_le_maximalRealSubfield (E := (quadraticBase K).toSubfield)).mpr
    (conjugation_fixed_field K).le

theorem quadraticLine_odd : TotallyOddLine (relativeLine H (signLine (conjugation K))) := by
  intro τ
  let x : H := ⟨(conjugation K).val,Subgroup.mem_zpowers _⟩
  refine ⟨subgroupEquivAlgEquiv H x, fun z =>
    IsCMField.complexEmbedding_complexConj K τ z, ?_⟩
  simpa only [relativeLine, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] using signLine_odd (conjugation K)

/-- The ideal coefficients are specified by the Frobenius signs for
the quadratic extension, with value zero at ramified primes. -/
def QuadraticSeries (L : ℂ → ℂ) : Prop :=
  ∃ ψ : Ideal (𝓞 (quadraticBase K)) →* ℂ,
    HasLocalValues (relativeLine H (signLine (conjugation K))) ψ ∧ IdealSeries ψ L

def RealAverage (h : EmbeddingType K → ℝ) : Prop :=
  ∀ L : ℂ → ℂ, QuadraticSeries K L →
    (∑ Φ, h Φ) / 2 ^ finrank ℚ (maximalRealSubfield K) =
      -(1 / 2 : ℝ) * (deriv L 0 / L 0).re - (1 / 4 : ℝ) * quadraticLogDiscr K

theorem quadraticSeries_exists (ht : AbelianTheta (quadraticBase K) K) :
    ∃ L : ℂ → ℂ, QuadraticSeries K L ∧ L 0 ≠ 0 := by
  obtain ⟨m,ψ,L,f,ε,hm,hv,hL,hε,hf,he⟩ := ht _ (quadraticLine_odd K)
  have hn : ε ≠ 0 := fun h => by simp [h] at hε
  have hg : ∀ z : ℂ, 0 < z.re →
      HasMellin (fun t => conj (f t)) z
        (oddCompleted (finrank ℚ (quadraticBase K)) (reflected L) z) := by
    intro z hz
    rw [← reflected_completed]
    exact mellin_conjugate (hf (conj z) hz)
  have eq := equation_of_theta (lineScale_pos hm.1) (reflected_diff hL.1) hL.1 hf hg
    (ε := ε) (fun t ht => by rw [he t ht]; simp [theta])
  have h1 : reflected L 1 ≠ 0 := by simpa [reflected] using hL.2.1 1 le_rfl
  exact ⟨L,⟨ψ,hv,hL⟩,(logDeriv_of_completed hn (reflected_diff hL.1 1) h1 eq).2.1⟩

variable [IsGalois ℚ K]

theorem quadratic_value {L : ℂ → ℂ} (h : QuadraticSeries K L) (hne : L 0 ≠ 0) :
    artinZ K 0 (inducedQuadratic (conjugation K)).character =
      ((deriv L 0 / L 0).re : ℂ) := by
  obtain ⟨ψ,hv,hL⟩ := h
  rw [inducedQuadratic_character, ← signLine_ind]
  refine real_log_of_self_dual _ _ _ ?_ hL.1 hne (induced_product H _ hv hL)
  rw [signLine_ind,quadraticInd_self_dual]

theorem RealAverage.to_complex {h : EmbeddingType K → ℝ} (ha : RealAverage K h)
    (ht : AbelianTheta (quadraticBase K) K) : YuanZhangAverage (artinZ K 0) h := by
  obtain ⟨L,hL,hn⟩ := quadraticSeries_exists K ht
  rw [YuanZhangAverage, quadratic_value K hL hn, ha L hL]
  push_cast
  ring

end Colmez
