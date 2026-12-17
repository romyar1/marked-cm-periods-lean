import ColmezArithmetic.SeparationExitDegree
import ColmezArithmetic.MarkedStage

/-!
# Descent of the residue fractions in the tower

First compare two splitting fields by a bijection on labels. Then use
the same inertia coset on a common splitting field for the original
type and the induced type. No independence assumption on different
marks enters the proof.
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K M : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    [Field M] [NumberField M] [IsGalois ℚ M]

/-- On a common splitting field the two events in the inertia average
are equal element by element. -/
theorem residueExit_induce {η : E →ₐ[ℚ] ℂ} (L : Overfield η) (S : EmbeddingType E)
    (α : M →ₐ[ℚ] ℂ) (ρ : L.L →ₐ[ℚ] M) (p : Nat.Primes) (ι : M →+* PadicAlgCl p.val) (h : ℕ) :
    residueExit (splitType α (L.induce S)) ρ p ι h =
      residueExit (splitType α S) (ρ.comp L.incl) p ι h := by
  let v := padicPrimeLift p ι
  rw [v.residueExit_eq _ _ ι 1 (one_smul _ _) h, v.residueExit_eq _ _ ι 1 (one_smul _ _) h]
  rfl

/-- Descent of the actual count from any larger normal splitting field. -/
theorem residueExit_restrict (φ : K →ₐ[ℚ] M) (α : M →ₐ[ℚ] ℂ) (S : EmbeddingType E)
    (τ : E →ₐ[ℚ] K) (p : Nat.Primes) (ι : M →+* PadicAlgCl p.val) (h : ℕ) :
    residueExit (splitType α S) (φ.comp τ) p ι h =
      localFraction φ (splitType (α.comp φ) S) τ p ι h := by
  have hi : Function.Injective (fun ρ : E →ₐ[ℚ] K => φ.comp ρ) :=
    fun _ _ he => AlgHom.ext fun x => φ.injective (AlgHom.congr_fun he x)
  have hs (ρ : E →ₐ[ℚ] M) : ∃ ξ : E →ₐ[ℚ] K, φ.comp ξ = ρ := by
    obtain ⟨g, rfl⟩ := exists_transport (φ.comp τ) ρ
    exact ⟨_, comp_restrict_label φ τ g⟩
  have hf (ρ : E →ₐ[ℚ] K) :
      φ.comp ρ ∈ residueFiber (φ.comp τ) p ι h ↔
      ρ ∈ residueFiber τ p (ι.comp φ.toRingHom) h := by
    simp [residueFiber]
  have hc : (residueFiber τ p (ι.comp φ.toRingHom) h).card =
      (residueFiber (φ.comp τ) p ι h).card := by
    refine card_bij (fun ξ _ => φ.comp ξ) (fun ξ hξ => (hf ξ).mpr hξ)
      (fun _ _ _ _ he => hi he) ?_
    intro ρ hρ
    obtain ⟨ξ, rfl⟩ := hs ρ
    exact ⟨ξ, (hf _).mp hρ, rfl⟩
  unfold localFraction residueExit
  rw [hc]
  congr 2
  symm
  refine card_bij (fun ξ _ => φ.comp ξ) ?_ (fun _ _ _ _ he => hi he) ?_
  · intro ξ hξ
    exact mem_filter.mpr ⟨(hf _).mpr (mem_filter.mp hξ).1, (mem_filter.mp hξ).2⟩
  · intro ρ hρ
    obtain ⟨ξ, rfl⟩ := hs ρ
    exact ⟨ξ, mem_filter.mpr ⟨(hf _).mp (mem_filter.mp hρ).1, (mem_filter.mp hρ).2⟩, rfl⟩

namespace ChosenBottom.Stage
open Scales
variable {S : EmbeddingType E} {α : M →ₐ[ℚ] ℂ} {φ : K →ₐ[ℚ] M} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((α.comp φ).comp τ)} {x : ℕ} (s : a.Stage x)
    (u : MarkPlaces a.F s.w (s.ζ ^ A x)) (ρ : s.L →ₐ[ℚ] M)
    (hu : α.comp ρ = (Φ u.val).toRatAlgHom)

include hu in
omit [IsGalois ℚ K] [IsGalois ℚ M] in
theorem long_mark_square : ρ.comp s.field.incl = φ.comp τ := by
  apply AlgHom.ext
  intro y
  apply α.injective
  have h := AlgHom.congr_fun hu (s.field.incl y)
  have he : Φ u.val (s.field.incl y) = Φ s.w (s.field.incl y) := by
    let := a.t
    exact RingHom.congr_fun u.property.1 (a.data.embedding y)
  exact h.trans (he.trans (AlgHom.congr_fun s.field.restriction y))

include hu in
/-- For any long mark, including at a wildly ramified prime, the
current stage count depends only on the fixed bottom label. -/
theorem long_mark_exit (p : Nat.Primes) (ι : M →+* PadicAlgCl p.val) (h : ℕ) :
    residueExit (splitType α (s.field.induce S)) ρ p ι h =
      localFraction φ (splitType (α.comp φ) S) τ p ι h := by
  refine (residueExit_induce s.field S α ρ p ι h).trans ?_
  exact (congrArg (fun t : E →ₐ[ℚ] M => residueExit (splitType α S) t p ι h)
    (s.long_mark_square u ρ hu)).trans (residueExit_restrict φ α S τ p ι h)

include hu in
/-- The average required by Arch.System, directly with the fraction
counted in the varying stage field at any long mark. -/
theorem long_mark_average (p : Nat.Primes) (h : ℕ) :
    (∑ ι, residueExit (splitType α (s.field.induce S)) ρ p ι h) / Module.finrank ℚ M =
      (arithmeticData K).beta (splitType (α.comp φ) S) τ p.val h := by
  simp_rw [s.long_mark_exit u ρ hu p]
  exact average_localFraction φ _ τ p h

end ChosenBottom.Stage
end Colmez
