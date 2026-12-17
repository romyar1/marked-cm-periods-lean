import ColmezArithmetic.StageFamilyShift
import ColmezArithmetic.RankGluedTensor
import ColmezArithmetic.StageWindow

/-!
# The period condition for every external translate away from N

The column and row terms of terminal gluing are supported on the places
over N. At any other prime the auxiliary displacement alone determines
the local denominator, uniformly over all summation indices.
-/
noncomputable section
open New New.Space New.Seesaw New.Exchange New.WeilData NumberField SharedLean.CM
open scoped Classical
namespace Colmez.Seesaw
open Terminal

theorem local_of_terminal_support {E I : Type} [Field E] [CMType E]
    (S : Finset (FinPlace E)) {N p : ℕ} (h : p.Coprime N)
    (hN : ∀ w ∈ S, (N : 𝓞 E) ∈ w.asIdeal)
    (d : 𝔸f E) (u : I → 𝔸f E) (hu : ∀ i, terminalIdem S * u i = u i) :
    u ∈ localPeriods I p d := by
  intro i w hw
  have hoff : (N : 𝓞 E) ∉ w.asIdeal := w.isPrime.notMem_of_isCoprime_of_mem h.cast hw
  have hs : w ∉ (S : Set (FinPlace E)).conjClosure := by
    rintro (hw'|hw')
    · exact hoff (hN w hw')
    · exact hoff (by simpa [mem_star_place] using hN (star w) hw')
  have he : evalAt w (terminalIdem S) = 0 := by simp [terminalIdem,hs]
  rw [← hu i, map_mul (evalAt w), map_mul (evalAt w), he]
  simp

end Colmez.Seesaw
namespace Colmez.ChosenBottom.Stage
open Scales RankChain Terminal Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

private theorem supported_single (r : ℕ) (p : Nat.Primes) (hp : p ≠ s.terminal l)
    (j : ℕ) (u : Cells x j → 𝔸f s.L)
    (hu : ∀ i, terminalIdem (s.factorHalf hx l hc) * u i = u i) :
    (Pi.single j u : s.Displacements) r ∈ localPeriods (Cells x r) p.val
      (algebraMap s.L (𝔸f s.L) (star ((s.branch hx l hc).aux : s.L))) := by
  by_cases hr : r = j
  · subst r
    rw [Pi.single_eq_same]
    have h : p.val.Coprime l.N := (Nat.coprime_primes p.property l.terminal.prime).mpr
      (fun he ↦ hp (Subtype.ext he))
    exact local_of_terminal_support _ h (fun _ hw ↦
      (mem_finPlacesAbove_iff l.terminal.prime).mp (Finset.mem_filter.mp hw).1) _ u hu
  · rw [Pi.single_eq_of_ne hr]
    exact zero_mem _

theorem pairShift_local (z : s.AuxVector) (j : ℕ) (y : s.GlueIndex hx l hc j)
    (r : ℕ) (p : Nat.Primes) (hp : p ≠ s.terminal l) :
    s.pairShift hx l hc z j y r ∈ localPeriods (Cells x r) p.val
      (algebraMap s.L (𝔸f s.L) (star ((s.branch hx l hc).aux : s.L))) := by
  refine add_mem (add_mem (s.supported_single hx l hc r p hp _ (s.columnShift hx l hc j y) ?_)
    (s.supported_single hx l hc r p hp _ (s.rowShift hx l hc j y) ?_))
    (s.auxShift_local hx l hc z r p.val)
  · intro i
    unfold columnShift terminalColumn
    simp only [Function.comp_apply]
    split <;> simp [pole_supported]
  · intro i
    unfold rowShift terminalRow
    simp only [Function.comp_apply]
    split <;> simp [star_pole_supported]

theorem externalShifts_local {T : ℕ → Type} (z : ∀ i, T i → s.AuxVector)
    (t : s.External hx l (AuxChoice x T)) (r : ℕ) (p : Nat.Primes) (hp : p ≠ s.terminal l) :
    s.externalShifts hx l hc z t r ∈ localPeriods (Cells x r) p.val
      (algebraMap s.L (𝔸f s.L) (star ((s.branch hx l hc).aux : s.L))) := by
  unfold externalShifts allShifts
  split
  · exact s.pairShift_local hx l hc _ _ _ r p hp
  · exact zero_mem _

end Colmez.ChosenBottom.Stage
