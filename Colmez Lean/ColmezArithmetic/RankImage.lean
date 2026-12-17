import ColmezArithmetic.RankLower
import Colmez.SeesawComparison
import Colmez.RankBessel
import Colmez.RankSource

/-!
# Rank and short columns in a realization by functions

The column space is allowed to be the full space of functions of the
terminal point. Only the source must be finite dimensional. An
injective linear realization of the lower endpoint is enough, as is
a comparison in the reverse direction through a linear observation
of the upper image.
-/

noncomputable section

open New New.Space NumberField Fintype Module Submodule
open Colmez.Seesaw Colmez.TraceKernel Colmez.RankSource

namespace Colmez.RankChain.Triangle

variable {E B T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
    (D : Triangle E B T) {𝔪 : Modulus E} {M : ℕ}
    (z : Auxiliary 𝔪 M) (o H : ℕ)

/-- The normalized forward operator on the fixed principal subspace,
in any length, including the empty chain. -/
def principalChain : D.level 𝔪 0 →ₗ[ℂ] D.Forms 0 M :=
  (weighted (D.up z o H) (index B T 𝔪) 0 M).comp (D.level 𝔪 0).subtype

variable (hf : Set.InjOn (forward (D.up z o H) 0 M) (D.level 𝔪 0))

include hf in
theorem principal_injective : Function.Injective (D.principalChain z o H) := by
  have hh := weighted_injective (D.up z o H) (index B T 𝔪)
    (fun _ _ ↦ Nat.cast_ne_zero.mpr card_ne_zero) (D.level 𝔪 0) hf (LinearEquiv.refl ℂ _)
  exact fun x y hxy ↦ Subtype.ext (hh x.prop y.prop hxy)

variable {V W A ι Z : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup Z] [Module ℂ Z]
    {n : ℕ} (hn : 0 < n) (U : ι → Module.End ℂ V) (s : Finset ι)
    (hU : ∀ i, U i ^ n = 1) (coords : ι → V ≃ₗ[ℂ] (Fin n → W))
    (hcoords : ∀ i ∈ s, ∀ x j, coords i x j = coords i ((U i ^ j.val) x) ⟨0, hn⟩)
    (P : V →ₗ[ℂ] D.level 𝔪 0) (b : ℝ)
    (hb : (finrank ℂ (LinearMap.ker P) : ℝ) ≤ b⁻¹ ^ 12 * finrank ℂ V)
    (hpos : 0 < (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V)

include hf hn hU hcoords hb hpos

/-- Nonvanishing before any upper comparison is used. -/
theorem principal_nonzero :
    ∃ x ∈ source n U s, D.principalChain z o H (P x) ≠ 0 :=
  lower_nonzero hn U s hU (fun i hi ↦ fixed_dimension hn (U i) (coords i) (hcoords i hi))
    P (D.principalChain z o H) ⊤ (fun _ _ ↦ trivial) (D.principal_injective z o H hf).injOn
    b hb hpos

omit hcoords in
/-- The output of the rank argument in the form needed by the marked
stage. The number of vectors is the true rank on the trace kernel. -/
theorem image_columns_fixed
    (hfix : ∀ i ∈ s, n * finrank ℂ (LinearMap.ker (1 - U i)) ≤ finrank ℂ V)
    (hcomm : ∀ i j, Commute (U i) (U j))
    (G : Gauges V A) (hp : ∀ i, G.preserves (U i)) (D₀ k a : ℕ)
    (hspan : span ℂ (G.short (shortBound D₀ s.card k a)) = ⊤)
    (e : D.Forms 0 M →ₗ[ℂ] Z) (he : Function.Injective e)
    (C : V →ₗ[ℂ] Z) {c : ℂ}
    (hss : ∀ x ∈ source n U s, e (D.principalChain z o H (P x)) = c • C x) :
    c ≠ 0 ∧ ∃ (r : ℕ) (x : Fin r → V),
      (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V ≤ r ∧
      (∀ i, x i ∈ source n U s ∧ x i ∈ G.integral ∧
        ∀ j, G.size j (x i) ^ 2 ≤ 4 ^ s.card * shortBound D₀ s.card k a) ∧
      LinearIndependent ℂ (fun i ↦ C (x i)) := by
  let L := e.comp (D.principalChain z o H)
  have hinj : Function.Injective L := he.comp (D.principal_injective z o H hf)
  obtain ⟨x, hx, hx'⟩ := lower_nonzero hn U s hU hfix P (D.principalChain z o H) ⊤
    (fun _ _ ↦ trivial) (D.principal_injective z o H hf).injOn b hb hpos
  have hc : c ≠ 0 := by
    intro hc
    apply hx'
    apply he
    rw [hss x hx, hc, zero_smul, map_zero]
  obtain ⟨h₁, h₂, y, hy, hy'⟩ := rank_and_short_images hn U s hU hcomm hfix
    G hp D₀ k a hspan P L C ⊤ b hb (fun _ _ ↦ trivial) hinj.injOn hc hss
  exact ⟨hc, _, y, h₂.trans h₁, hy, hy'⟩

/-- Coordinate version of the fixed-space estimate. -/
theorem image_columns (hcomm : ∀ i j, Commute (U i) (U j))
    (G : Gauges V A) (hp : ∀ i, G.preserves (U i)) (D₀ k a : ℕ)
    (hspan : span ℂ (G.short (shortBound D₀ s.card k a)) = ⊤)
    (e : D.Forms 0 M →ₗ[ℂ] Z) (he : Function.Injective e)
    (C : V →ₗ[ℂ] Z) {c : ℂ}
    (hss : ∀ x ∈ source n U s, e (D.principalChain z o H (P x)) = c • C x) :
    c ≠ 0 ∧ ∃ (r : ℕ) (x : Fin r → V),
      (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V ≤ r ∧
      (∀ i, x i ∈ source n U s ∧ x i ∈ G.integral ∧
        ∀ j, G.size j (x i) ^ 2 ≤ 4 ^ s.card * shortBound D₀ s.card k a) ∧
      LinearIndependent ℂ (fun i ↦ C (x i)) := by
  exact D.image_columns_fixed z o H hf hn U s hU P b hb hpos
    (fun i hi ↦ fixed_dimension hn (U i) (coords i) (hcoords i hi))
    hcomm G hp D₀ k a hspan e he C hss

/-- A linear observation of the upper functions can instead give the
comparison in the lower target. Its injectivity is unnecessary. -/
theorem observed_columns (hcomm : ∀ i j, Commute (U i) (U j))
    (G : Gauges V A) (hp : ∀ i, G.preserves (U i)) (D₀ k a : ℕ)
    (hspan : span ℂ (G.short (shortBound D₀ s.card k a)) = ⊤)
    (e : Z →ₗ[ℂ] D.Forms 0 M) (C : V →ₗ[ℂ] Z) {c : ℂ}
    (hss : ∀ x ∈ source n U s, D.principalChain z o H (P x) = c • e (C x)) :
    c ≠ 0 ∧ ∃ (r : ℕ) (x : Fin r → V),
      (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V ≤ r ∧
      (∀ i, x i ∈ source n U s ∧ x i ∈ G.integral ∧
        ∀ j, G.size j (x i) ^ 2 ≤ 4 ^ s.card * shortBound D₀ s.card k a) ∧
      LinearIndependent ℂ (fun i ↦ C (x i)) := by
  obtain ⟨hc, r, x, hr, hx, hi⟩ := D.image_columns z o H hf hn U s hU coords hcoords
    P b hb hpos hcomm G hp D₀ k a hspan LinearMap.id Function.injective_id (e.comp C) hss
  exact ⟨hc, r, x, hr, hx, LinearIndependent.of_comp e hi⟩

end Colmez.RankChain.Triangle
