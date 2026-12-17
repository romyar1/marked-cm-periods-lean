import ColmezArithmetic.SeparationRaySign
import ColmezArithmetic.AbelianTheta
import DedekindZetaZeroFree.Theta.Profiles.RayParityKernels

/-!
# Normalization of the Gaussian theta series for an odd ray character

The Gaussian on each real line has Mellin transform one half of
the real gamma factor. For a totally odd character the constant is
removed by multiplying the series by two to the field degree. This
real scaling preserves the root number, including for nonreal characters.
-/
noncomputable section
open SharedLean.Artin NumberField NumberField.InfinitePlace Module Finset
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical ComplexConjugate
namespace Colmez.Ray
variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

def asIdeal (ψ : RayClassCharacter F m) : Ideal (𝓞 F) →* ℂ where
  toFun := ψ
  map_one' := by rw [Ideal.one_eq_top]; exact ψ.map_top'
  map_mul' := ψ.map_mul'

theorem signs_all {ψ : RayClassCharacter F m} (h : OddSigns ψ)
    (g : ∀ v : RayCoset.RealPlaces F, ∃ α : 𝓞 F, α ≠ 0 ∧ α - 1 ∈ m ∧
      ∀ w : RayCoset.RealPlaces F, Real.sign (RayCoset.realEmbedding F w (α : F)) =
        (((if w = v then -1 else 1 : ℤˣ) : ℤ) : ℝ)) :
    (univ.filter fun v => ψ (Ideal.span {(g v).choose}) = -1) = univ := by
  apply filter_true_of_mem
  intro v _
  exact h v _ (g v).choose_spec.1 (g v).choose_spec.2.1 (g v).choose_spec.2.2

variable (F) [IsTotallyReal F]

theorem all_real : nrComplexPlaces F = 0 ∧ nrRealPlaces F = finrank ℚ F := by
  have : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v => not_isReal_iff_isComplex.mpr v.2 (IsTotallyReal.isReal v.1)⟩
  have hc : nrComplexPlaces F = 0 := Fintype.card_eq_zero
  have h := card_add_two_mul_card_eq_rank F
  exact ⟨hc,by simpa only [hc,mul_zero,add_zero] using h⟩

theorem odd_archimedean (s : ℂ) :
    2 ^ finrank ℚ F * RayParity.κδ F univ s = oddGamma s ^ finrank ℚ F := by
  obtain ⟨hc,hr⟩ := all_real F
  simp only [RayParity.κδ,hc,hr,mem_univ,↓reduceIte,prod_const,card_univ,
    pow_zero,inv_one,mul_one,oddGamma]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]

variable {F}

theorem scale_gaussian {L : ℂ → ℂ} {f : ℝ → ℂ} {ε : ℂ} {D : ℝ}
    (hf : ∀ s : ℂ, 0 < s.re → HasMellin f s (RayParity.κδ F univ s * L s))
    (he : ∀ t : ℝ, 0 < t → theta f (D * t)⁻¹ = ε * conj (theta f t)) :
    ∃ g : ℝ → ℂ, (∀ z : ℂ, 0 < z.re → HasMellin g z (oddCompleted (finrank ℚ F) L z)) ∧
      ∀ t : ℝ, 0 < t → theta g (D * t)⁻¹ = ε * conj (theta g t) := by
  let c : ℂ := 2 ^ finrank ℚ F
  refine ⟨fun t => c * f t,?_,?_⟩
  · intro z hz
    have h := hasMellin_const_smul (hf z hz).1 c
    simp only [smul_eq_mul, (hf z hz).2, c, ← mul_assoc, odd_archimedean] at h
    exact h
  · have hθ (t) : theta (fun u => c * f u) t = c * theta f t := by
      rw [theta,theta,mul_left_comm]
    intro t ht
    rw [hθ,hθ,he t ht,map_mul,show conj c = c by unfold c; rw [map_pow,map_ofNat],mul_left_comm]

end Colmez.Ray
