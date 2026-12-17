import ColmezArithmetic.PolarizedSign
import ColmezArithmetic.MarkedContributions

/-!
# The marked error and the sign threshold

Specialize the odd functional equation at the actual mark. A linear
functional supported at the identity supplies the one scalar needed by
the algebraic comparison lemma. No global period functional is required.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez.CMModel
variable {E K : Type} [Field E] [NumberField E]
    [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E}
    (A : CMModel (ω.comp j) S) (i : Fin A.n)

set_option maxHeartbeats 950000 in
theorem component_threshold :
    2 * (A.C.part A.D i : ℂ) =
      threshold (artinZ K 1) (marked (splitType (ω.comp j) S) (A.τ i)) (rootDiscr E) +
        2 * A.componentError i := by
  let a : (K ≃ₐ[ℚ] K) → ℂ := marked (splitType (ω.comp j) S) (A.τ i)
  have ha : a (1 : K ≃ₐ[ℚ] K) = 1 := marked_one _ (A.mark i)
  obtain ⟨T,he⟩ := EvaluationTower.realize_mark ω j S (A.τ i)
  have hb := (conjugation K).marked_pair T 1
  rw [he] at hb
  let z := -A.contribution i - conductor K a / 2
  let R : Functional (K ≃ₐ[ℚ] K) := (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) 1).smulRight z
  have hr : R a = z := by simp [R,ha]
  have hc : ComponentIdentity R (conductor K) a (A.C.part A.D i) (rootDiscr E) := by
    rw [ComponentIdentity,hr]
    unfold z contribution a
    ring
  have hm := comparison (conjugation K) R _ _ _ (artinZ_trivial K) (conductor_one K)
    (cm_lineTheory K).functionalEquation a (av_class _) ha hb (rootDiscr_pos E) hc
  have hd : discrepancy R (artinZ K 0) a = A.componentError i := by
    rw [discrepancy,LinearMap.sub_apply,LinearMap.comp_apply,hr]
    unfold z componentError a
    ring
  rw [hd] at hm
  exact hm

theorem positive_of_threshold
    (h : threshold (artinZ K 1) (marked (splitType (ω.comp j) S) (A.τ i)) (rootDiscr E) ≤
      2 * (A.C.part A.D i : ℂ)) : ∃ x : ℝ, 0 ≤ x ∧ A.componentError i = x := by
  rw [A.component_threshold i, le_add_iff_nonneg_right, Complex.nonneg_iff] at h
  simp only [two_mul,Complex.add_re,Complex.add_im] at h
  refine ⟨(A.componentError i).re,by linarith [h.1],?_⟩
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith [h.2]

end Colmez.CMModel
