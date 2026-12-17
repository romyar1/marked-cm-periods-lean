import ColmezArithmetic.GraphCompatibleModels
import ColmezArithmetic.RectInduction
import ColmezArithmetic.CanonicalSplitting

/-!
# The component degree belongs to a marked CM type

Given any two compatible models over nested splitting fields, use
induction with the identity inclusion of the original CM field. Its
relative discriminant contributes zero. Comparison with the normal
closure then treats two unrelated splitting fields.
-/
noncomputable section
open New NumberField SharedLean.CM
open scoped Classical Real ComplexOrder
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    [Field L] [NumberField L] [IsGalois ℚ L]
    {η : K →ₐ[ℚ] ℂ} {ξ : L →ₐ[ℚ] ℂ} {S : EmbeddingType E}

set_option maxHeartbeats 1600000 in
theorem same_mark_degree (φ : K →ₐ[ℚ] L) (hφ : ξ.comp φ = η)
    (A : CMModel η S) (B : CMModel ξ S) (ha : A.Compatible) (hb : B.Compatible)
    (k : Fin A.n) (i : Fin B.n) (he : B.τ i = φ.comp (A.τ k)) :
    B.C.part B.D i = A.C.part A.D k := by
  subst η
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨j,rfl⟩ : ∃ j : L →ₐ[ℚ] Qbar, ω.comp j = ξ :=
    ⟨(splittingMap L ω).comp (splitMark ξ),splitMark_spec ω ξ⟩
  let F := baseField ((ω.comp (j.comp φ)).comp (A.τ k))
  let M : MarkedSplitting ω (j.comp φ) (A.τ k) F :=
    ⟨L,φ,j,φ.comp (A.τ k),rfl,rfl,rfl⟩
  have h := compatible_induction ω M B A hb ha (i := i) (k := k) he
  change 2 * B.C.part B.D i = 2 * A.C.part A.D k + Real.log (rootDiscr E / rootDiscr E) at h
  rw [div_self (SharedLean.CM.rootDiscr_pos E).ne',Real.log_one,add_zero] at h
  linarith

def HasComponentHeight (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) (h : ℝ) : Prop :=
  ∃ (A : CMModel (galoisClosureC E).val S) (i : Fin A.n),
    A.Compatible ∧ A.τ i = splitMark τ ∧ h = A.C.part A.D i

def componentHeight (S : EmbeddingType E) (τ : E →ₐ[ℚ] ℂ) : ℝ :=
  sInf {h : ℝ | HasComponentHeight S τ h}

theorem has_component_height {τ : E →ₐ[ℚ] ℂ} (ht : τ ∈ S.val) :
    ∃ h, HasComponentHeight S τ h := by
  obtain ⟨A,_,ha⟩ := compatible_models E _ (galoisClosureC E).val S (splitMark τ)
  have hm : splitMark τ ∈ Set.range A.τ := by rw [A.covers]; exact ht
  obtain ⟨i,hi⟩ := hm
  exact ⟨_,A,i,ha,hi,rfl⟩

theorem componentHeight_eq (B : CMModel η S) (hb : B.Compatible) (i : Fin B.n) :
    componentHeight S (η.comp (B.τ i)) = B.C.part B.D i := by
  obtain ⟨φ,hφ⟩ := closure_factor (B.τ i) η
  obtain ⟨h₀,hh⟩ := has_component_height (B.mark i)
  have hu (h : ℝ) (hh : HasComponentHeight S (η.comp (B.τ i)) h) : h = B.C.part B.D i := by
    obtain ⟨A,k,ha,hk,rfl⟩ := hh
    refine (same_mark_degree φ hφ A B ha hb k i ?_).symm
    rw [hk]
    exact AlgHom.ext fun x => η.injective (AlgHom.congr_fun hφ (splitMark (η.comp (B.τ i)) x)).symm
  have he : {h : ℝ | HasComponentHeight S (η.comp (B.τ i)) h} = {B.C.part B.D i} :=
    Set.ext fun h => ⟨hu h,fun hh' => (show h = h₀ from
      (show h = B.C.part B.D i from hh').trans (hu _ hh).symm).symm ▸ hh⟩
  rw [componentHeight,he,csInf_singleton]

end Colmez
