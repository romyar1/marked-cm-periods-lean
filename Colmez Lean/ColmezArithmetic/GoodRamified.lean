import ColmezArithmetic.GoodRealAction

/-!
# Fixed-prime block comparisons from the original smooth frame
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

variable {I T : Type} [Fintype I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val])

def bottomAction (v : 𝓞 a.F) : I → ℂ_[p.val] :=
  fun i => (s.bottomEmbedding M B p ι (s.bottomBlock (e i)) v : ℂ_[p.val])

/-- Rigidified comparison under integral similitudes from the
bottom field. The unit lives in the original smooth parameter ring. -/
def SmoothSimilitudes : Prop :=
  ∀ (v : 𝓞 a.F) (n : ℕ), v * star v = (n : 𝓞 a.F) → n ≠ 0 →
    ∃ G : MvPowerSeries I ℂ_[p.val], G.constantCoeff = 1 ∧
      G ∈ Local.SmoothChart.functions P.u P.zero ∧
      rescale (s.bottomAction M B p ι e v) U = G * U ^ n

omit [Fintype I] [IsGalois ℚ K] in
theorem scaled_similitudes {t : I → ℂ_[p.val]} (ht : ∀ i, Integral (rescale t (P.u i)))
    (h : s.SmoothSimilitudes M B p ι e P U) (v : 𝓞 a.F) (n : ℕ)
    (hv : v * star v = (n : 𝓞 a.F)) (hn : n ≠ 0) :
    Equivalent (rescale (s.bottomAction M B p ι e v) (rescale t U)) (rescale t U ^ n) := by
  obtain ⟨G,hg,hG,he⟩ := h v n hv hn
  refine ⟨_,by simp [hg],scaled_smooth_integral ht hG,?_⟩
  rw [rescale_rescale,mul_comm t,← rescale_rescale,he,map_mul,map_pow]

omit [IsGalois ℚ K] in
theorem fixedComparisons_of_smooth {t : I → ℂ_[p.val]} (ht : ∀ i, Integral (rescale t (P.u i)))
    (h : s.SmoothFrame M B p ι e P U) (hm : s.SmoothSimilitudes M B p ι e P U) :
    s.FixedComparisons M B p ι (fun i => s.bottomBlock (e i)) (rescale t U) := by
  have hc := s.cartierFrame_of_smooth M B p ι e ht h
  refine ⟨hc.origin,cube_diagonal hc.origin hc.cube,?_,
    fun i j _ z => s.block_adjoint M B p ι e hc i j z⟩
  intro i v n hv hn
  let b := fun k => s.bottomBlock (e k)
  have he := (s.scaled_similitudes M B p ι e P U ht hm v n hv hn).shrink
    (axis_bounded b i (a := (1 : ℂ_[p.val])) (by simp))
  have ha : s.bottomAction M B p ι e v * axis b i 1 =
      axis b i (s.bottomEmbedding M B p ι i v : ℂ_[p.val]) := by
    funext k
    by_cases hb : b k = i
    · simp [bottomAction,axis,b] at hb ⊢
      simp [hb]
    · simp [axis,hb]
  rwa [rescale_rescale,ha,map_pow] at he
end Colmez.ChosenBottom.Stage
