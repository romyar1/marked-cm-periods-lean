import ColmezArithmetic.LiftTheorem
import ColmezArithmetic.TerminalHalf

/-!
# Vanishing traces give differences of central translations

The zero-trace condition is indexed by the prime divisors of a factor
of N. At every place over N we may use the translation on one of the
two conjugate places, with support in that same pair.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankScalar

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

theorem exists_difference {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (hn : (n : ℂ) ≠ 0) {T : Module.End ℂ V} (hT : T ^ n = 1) {v : V}
    (hv : TraceKernel.cyclicTrace n T v = 0) : ∃ y, y - T y = v := by
  have hh := TraceKernel.map_difference hn hT ⊤ (fun _ _ => trivial)
  obtain ⟨y,_,hy⟩ := (show v ∈ (⊤ : Submodule ℂ V) ⊓ LinearMap.ker (TraceKernel.cyclicTrace n T)
    from ⟨trivial,hv⟩) |> (SetLike.ext_iff.mp hh v).mpr
  exact ⟨y,hy⟩

theorem trace_difference (u : s.ScalarAction hx l hc)
    {φ : s.Source hx l hc} (hφ : φ ∈ s.traceSource hx l hc u)
    {w : FinPlace s.L} (hw : w ∈ u.places) :
    ∃ ψ : s.Source hx l hc, ψ - u.U w ψ = φ := by
  have hn : ((l.N - 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt l.terminal.prime.one_lt).ne'
  have ht := TraceKernel.mem_source.mp hφ w hw
  exact exists_difference hn (u.order w) ht

set_option maxHeartbeats 800000 in
theorem central_difference {φ : s.Source hx l hc}
    (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc))
    (w : FinPlace s.L) (hw : (l.N : 𝓞 s.L) ∈ w.asIdeal) :
    ∃ (ν : unitary (𝔸f s.L)) (ψ : s.Source hx l hc), ν.val ∈ Ô s.L ∧
      (∀ v : FinPlace s.L, v ≠ w → star v ≠ w → ν.val v = 1) ∧
      ψ.val - algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
        (scalarFin (Rows x 0) ν) ψ.val = φ.val := by
  let D₀ := s.branch hx l hc
  have hN := D₀.norm
  have hdiv : D₀.z * star D₀.z ∈ w.asIdeal := hN.symm ▸ hw
  obtain ⟨v,hv,he⟩ : ∃ v ∈ places l.N D₀.z, v = w ∨ v = star w := by
    rcases w.isPrime.mem_or_mem hdiv with h|h
    · exact ⟨w,(places_iff l.terminal.prime hN).mpr h,.inl rfl⟩
    · exact ⟨star w,(places_iff l.terminal.prime hN).mpr (by rwa [mem_star_place]),.inr rfl⟩
  obtain ⟨ψ,hψ⟩ := s.trace_difference hx l hc (s.action hx l hc) hφ (w := v) hv
  obtain ⟨hi,hs⟩ := s.residueScalar_support l D₀.z hN v hv
  refine ⟨s.residueScalar l D₀.z hN v, ψ, hi, ?_, congrArg Subtype.val hψ⟩
  intro q hq hq'
  rcases he with rfl|rfl
  · exact hs q hq hq'
  · exact hs q (fun h => hq' (by rw [h,star_star])) (fun h => hq (star_injective h))

end Colmez.ChosenBottom.Stage
