import ColmezArithmetic.FixedAction
import ColmezArithmetic.FixedCost

/-!
# Fixed-prime frame estimates from the actual bottom-field comparisons
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.Local.Fixed

theorem discr_adjoint {A σ R : Type} [DecidableEq A] [Field R] [NumberField R]
    {p : ℕ} [Fact p.Prime] (f : A → (R →ₐ[ℚ] ℂ_[p])) (hf : Function.Injective f)
    (b : σ → A) (U : MvPowerSeries σ ℂ_[p]) {t : ℂ_[p]}
    (ht : ‖t‖ ≤ Real.sqrt ‖(NumberField.discr R : ℂ_[p])‖) (i j : A) (hij : i ≠ j)
    (h : ∀ z : 𝓞 R, Equivalent (biform U (axis b i (f i z)) (axis b j 1))
      (biform U (axis b i 1) (axis b j (f j z)))) : Adjunction b i j U t := by
  obtain ⟨z,hz⟩ := discr_separation (f i) (f j) (hf.ne hij)
  exact ⟨f i z, f j z, norm_le_one_of_isIntegral (f i).toRingHom z.property,
    norm_le_one_of_isIntegral (f j).toRingHom z.property, ht.trans hz, h z⟩

end Colmez.Local.Fixed

namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open MvPowerSeries Local.Fixed

local notation "Freal" => maximalRealSubfield a.F

variable {σ : Type} (b : σ → InfinitePlace a.F) (U : MvPowerSeries σ ℂ_[p.val])

/-- A normalized rigidified frame on the original Cartier disc.
The similitude and adjunction inputs range over integers in the two
actual bottom fields. No separating elements or disc costs are given. -/
structure FixedComparisons : Prop where
  normalized : U.constantCoeff = 1
  cube : Cube U
  similitude : ∀ (i : InfinitePlace a.F) (v : 𝓞 a.F) (n : ℕ),
    v * star v = (n : 𝓞 a.F) → n ≠ 0 →
      Equivalent (rescale (axis b i (s.bottomEmbedding M B p ι i v : ℂ_[p.val])) U)
        (rescale (axis b i 1) U ^ n)
  adjunction : ∀ (i j : InfinitePlace a.F), i ≠ j → ∀ z : 𝓞 Freal,
    Equivalent (biform U (axis b i (s.realEmbedding M B p ι i z)) (axis b j 1))
      (biform U (axis b i 1) (axis b j (s.realEmbedding M B p ι j z)))

set_option maxHeartbeats 600000 in
omit [IsGalois ℚ K] in
theorem fixed_adjoint (h : s.FixedComparisons M B p ι b U)
    {t : ℂ_[p.val]} (ht : ‖t‖ ≤ Real.sqrt ‖(NumberField.discr Freal : ℂ_[p.val])‖)
    (i j : InfinitePlace a.F) (hij : i ≠ j) : Adjunction b i j U t := by
  exact discr_adjoint (s.realEmbedding M B p ι) (s.realEmbedding_injective M B p ι)
    b U ht i j hij (h.adjunction i j hij)

omit [IsGalois ℚ K] in
theorem frame_of_comparisons (hp : p.val ∣ a.Q) (h : s.FixedComparisons M B p ι b U)
    {t : ℂ_[p.val]} (ht : ‖t‖ ≤ Real.sqrt ‖(NumberField.discr Freal : ℂ_[p.val])‖) :
    Frame b (s.bottomBlock s.w) U t := by
  refine ⟨h.normalized, h.cube, fun i => ?_, fun i j _ => s.fixed_adjoint M B p ι b U h ht i j⟩
  obtain ⟨v,n,hv,hu,hn⟩ := s.bottom_multiplier M B p ι hp i
  have hv0 : v ≠ 0 := by
    intro he; subst v; simp at hu
  have hn0 : n ≠ 0 := by
    intro he; subst n
    exact mul_ne_zero hv0 (star_ne_zero.mpr hv0) (by simpa using hv)
  exact ⟨_, n, hu, hn, h.similitude i v n hv hn0⟩

end Colmez.ChosenBottom.Stage
