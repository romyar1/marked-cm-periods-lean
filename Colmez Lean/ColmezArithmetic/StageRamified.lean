import ColmezArithmetic.TerminalDifference
import ColmezArithmetic.TerminalRepresentation
import ColmezArithmetic.TerminalClassSum

/-!
# The trace kernel is ramified at the weight places

The norm generator and the weight can select different halves of the
split prime. The central difference is supported on the conjugate pair
and hence applies to either choice.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    {n : Type} [Fintype n] [DecidableEq n] (i : n ⊕ Unit ≃ Rows x 0)
    (g : Gf s.L (Rows x 0))

theorem trace_ramified {P : Finset (FinPlace s.L)} [Fact l.N.Prime] [Λ : IsSplitLevel P l.N]
    {φ : s.Source hx l hc} (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc)) :
    φ.val ∈ ramified (formRep i g (s.diagram hx).input ((s.diagram hx).sourceTwist 0) P) := by
  apply ramified_of_differences
  intro w
  have hw := (Λ.natCast_mem_iff w.val).mpr (.inl w.prop)
  obtain ⟨ν,ψ,hi,hs,he⟩ := s.central_difference hx l hc hφ w.val hw
  exact ⟨ν,ψ.val,hi,hs,he⟩

theorem weight_ramified [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    {φ : s.Source hx l hc} (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc)) :
    letI := weight_split ι l.terminal.stageSplit
    (weightPlaces s.L ι).card = s.f ∧
    φ.val ∈ ramified (formRep i g (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
      (weightPlaces s.L ι)) := by
  let := weight_split ι l.terminal.stageSplit
  exact ⟨weight_card ι l.terminal.stageSplit,s.trace_ramified hx l hc i g hφ⟩

end Colmez.ChosenBottom.Stage
