import ColmezArithmetic.GoodCartierColumns
import ColmezArithmetic.GoodChart

/-!
# The scaled cubical frame from the original smooth frame
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (e : I ≃ InfinitePlace s.L)

omit [IsGalois ℚ K] [DecidableEq I] in
theorem cartierFrame_of_smooth {A : Parameters I T p.val} {t : I → ℂ_[p.val]}
    {U : MvPowerSeries I ℂ_[p.val]} (ht : ∀ i, Integral (rescale t (A.u i)))
    (h : s.SmoothFrame M B p ι e A U) : s.CartierFrame M B p ι e (rescale t U) := by
  have he : (rescale t U).constantCoeff = 1 := by simp [h.normalized]
  have hc : Cubical (rescale t U) := by
    obtain ⟨V,hV,hc⟩ := h.cube
    exact ⟨_,by simp [hV.1],scaled_comparison ht hV,rescale_cube t hc⟩
  have hi : SymmetricFrame (rescale t U) := by
    obtain ⟨V,hV,hi⟩ := h.inverse
    exact ⟨_,by simp [hV.1],scaled_comparison ht hV,rescale_inverse t hi⟩
  refine ⟨he,hc,square_of_inversion he hc hi,fun z => ?_⟩
  obtain ⟨V,hV,hz⟩ := h.rosati z
  exact ⟨_,by simp [hV.1],scaled_comparison ht hV,rescale_adjoint t hz⟩
end Colmez.ChosenBottom.Stage
