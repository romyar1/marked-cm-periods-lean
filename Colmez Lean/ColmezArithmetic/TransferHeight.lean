import ColmezArithmetic.SeparationSizeHeight
import ColmezArithmetic.MarkedContributions
import ColmezArithmetic.ComponentInduction

/-!
# Induction of a single mark and the height per dimension

The conductor is unchanged on inflating the marked function. The
change of the root discriminant therefore cancels in each summand
of the stable height. The restriction fibres have equal size.
-/
noncomputable section
open NumberField SharedLean.CM Finset
open scoped Classical Real
namespace Colmez.MarkedSplitting
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} {M : MarkedSplitting ω j τ F}
    {B : CMModel (ω.comp M.ι) (F.induce S)} {A : CMModel (ω.comp j) S}

omit [IsCMField E] in
theorem Transfers.contribution (h : M.Transfers B A) {i : Fin B.n} {k : Fin A.n}
    (hi : (B.τ i).comp F.incl = M.incl.comp (A.τ k)) :
    B.contribution i = A.contribution k := by
  have he : (marked (splitType (ω.comp M.ι) (F.induce S)) (B.τ i) :
      (M.M ≃ₐ[ℚ] M.M) → ℂ) = marked (splitType (ω.comp M.ι) S) (M.incl.comp (A.τ k)) := by
    rw [← hi]
    exact marked_preimage (fun ρ : F.L →ₐ[ℚ] M.M => ρ.comp F.incl)
      (fun _ _ => rfl) (splitType (ω.comp M.ι) S) (B.τ i)
  have hι : (ω.comp M.ι).comp M.incl = ω.comp j := congrArg ω.comp M.compatible
  have ht : ((ω.comp M.ι).comp M.incl).comp (A.τ k) ∈ S.val := by rw [hι]; exact A.mark k
  have hf := h hi
  rw [Real.log_div (rootDiscr_pos _).ne' (rootDiscr_pos _).ne'] at hf
  have hh := congrArg Complex.ofReal hf
  unfold CMModel.contribution
  rw [he,conductor_inflation _ _ _ _ ht,hι]
  push_cast at hh
  linear_combination hh / 2

omit [IsCMField E] in
theorem Transfers.multiple (h : M.Transfers B A) :
    ∃ d : ℕ, B.n = d * A.n ∧ B.height = d * A.height := by
  have hn : 0 < A.n := by
    have h := Module.finrank_pos (R := ℚ) (M := E)
    rw [← A.size] at h
    omega
  choose pr hpr using M.above B A
  let t : Fin A.n := ⟨0, hn⟩
  let d := (univ.filter fun i => pr i = t).card
  have hd (k : Fin A.n) : (univ.filter fun i => pr i = k).card = d := M.uniform_count B A pr hpr k t
  refine ⟨d, ?_, ?_⟩
  · have hm (i : Fin B.n) (_ : i ∈ univ) : pr i ∈ univ := mem_univ _
    have he := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, hd, card_univ, Fintype.card_fin] at he
    exact he.symm.trans (Nat.mul_comm _ _)
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,← B.sum_contribution,← A.sum_contribution,
      ← sum_fibres pr d hd]
    exact sum_congr rfl fun i _ => h.contribution (hpr i)

omit [IsCMField E] in
theorem Transfers.per_dimension (h : M.Transfers B A) :
    B.C.height = B.n * (A.C.height / A.n) := by
  obtain ⟨d, hn, hh⟩ := h.multiple
  have hpos : (A.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun he =>
    (Module.finrank_pos (R := ℚ) (M := E)).ne' (A.size.symm.trans (by simp [he])))
  unfold CMModel.height at hh
  have hnr : (B.n : ℝ) = d * (A.n : ℝ) := by exact_mod_cast hn
  rw [hnr] at hh ⊢
  rw [mul_assoc, mul_div_cancel₀ _ hpos]
  linarith

end Colmez.MarkedSplitting
