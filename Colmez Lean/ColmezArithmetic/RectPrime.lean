import ColmezArithmetic.RectComparison
import ColmezArithmetic.SeparationTracePrime
import ColmezArithmetic.SeparationTraceModels
import ColmezArithmetic.TypeEnumeration

/-!
# Combining all four integral maps at one prime

The two rows give the unit factors. The denominator of the adjoint
column is read on the conjugated labels, without a choice of generators
of the relative different away from the chosen rational prime.
-/
noncomputable section
open NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.Rect
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000

variable {E B K L : Type} [Field E] [NumberField E] [IsCMField E]
    [Field B] [NumberField B] [IsCMField B] [Algebra E B]
    [Field K] [NumberField K] [IsGalois ℚ K] [Field L] [NumberField L]
    {n m : ℕ} {C C' : HodgeChart L n} {D D' : HodgeChart L m} {σ : L →+* ℂ}
    {P : Frame C σ} {P' : Frame C' σ} {Q : Frame D σ} {Q' : Frame D' σ}
    {α : Fin n → B →ₐ[ℚ] ℂ} {β : Fin m → E →ₐ[ℚ] ℂ}
    {r : Fin n → Fin m} {p : ℕ}
    {f : Matrix (Fin m) (Fin n) ℂ} {u : Matrix (Fin n) (Fin m) ℂ} {γ : B}

theorem prime_of_lifts (a : E →ₐ[ℚ] B) (ha : ∀ x, a x = algebraMap E B x)
    (τ : Fin n → B →ₐ[ℚ] K) (hi : Function.Injective τ) (φ : K →ₐ[ℚ] L)
    (hα : ∀ i z, α i z = σ (φ (τ i z))) (ν : Fin m → E →ₐ[ℚ] L)
    (hC : CyclicFrame (fun i => φ.comp (τ i)) C.lattice)
    (hC' : CyclicFrame (fun i => φ.comp (τ i)) C'.lattice)
    (hD : CyclicFrame ν D.lattice) (hD' : CyclicFrame ν D'.lattice)
    (hP : Family P P') (hQ : Family Q Q')
    (hr : Function.Surjective r) (res : ∀ i k, r k = r i → (τ k).comp a = (τ i).comp a)
    (hp : p.Prime) (pair : TraceColumn.Pair α β r P.u.lattice Q.u.lattice p f u γ)
    (l : Lift P Q (linear f)) (t : Lift Q P (linear u))
    (l' : Lift Q' P' (linear fᴴ)) (t' : Lift P' Q' (linear uᴴ)) (i : Fin n) :
    AtPrime p (2 * (C.part C' i - D.part D' (r i)) - Real.log (rootDiscr B / rootDiscr E)) := by
  have h := direct_block (e := fun i => φ.comp (τ i)) pair hα l.reads t.reads
  have h' := dual_block (e := fun i => φ.comp (τ i)) pair hα t'.reads l'.reads
  have ht : Function.Injective (fun i => dualLabel (τ i)) :=
    dualLabel_involution.injective.comp hi
  have hres (i k) (he : r k = r i) := dualLabel_restrict_eq a (res i k he)
  have hd := block_norms a ha τ hi φ hC hD res l.integral t.integral h hp pair.generator i
  have hd' := block_norms a ha (fun i => dualLabel (τ i)) ht φ hC'.dual hD' hres
    t'.integral l'.integral h' hp pair.generator i
  have ne (i) : φ.comp (τ i) γ ≠ 0 := (map_ne_zero _).mpr pair.generator.ne_zero
  have ne' (i) : dualLabel (φ.comp (τ i)) γ ≠ 0 := (map_ne_zero _).mpr pair.generator.ne_zero
  exact atPrime_of_norms E (φ.comp (dualLabel (τ i))) hp
    (part_formula hP hQ l l' hr ne ne' h h' i) hd.1 hd'.2

end Colmez.Rect
