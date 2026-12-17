import ColmezArithmetic.StageAdelicSpaces
import ColmezArithmetic.StageThetaEntry
import ColmezArithmetic.TerminalLinearCombination

/-!
# Integral combinations of short trace columns

The same combination is used in the matrix product and in the
actual upper integral. It lies in the simultaneous trace kernel,
and before application of the local operator it is dual integral.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N] [PadicPlace l.N]
    (hι : ιₚ = complexToCp ι) {r : ℕ}
    (φ : Fin r → s.Source hx l hc) (z : Fin r → embValRing)

def combine : s.Source hx l hc := ∑ i, (z i : ℂ) • φ i

theorem combine_trace (u : s.ScalarAction hx l hc)
    (h : ∀ i, φ i ∈ s.traceSource hx l hc u) :
    s.combine hx l hc φ z ∈ s.traceSource hx l hc u :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

omit Λ in
theorem combine_value (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    {Z L : Type} [Field L] (ρ : L →+* PadicAlgCl l.N) (V : Matrix Z (Fin r) L)
    (p : s.Points) (k : s.Output hx) (q : Z)
    (hv : ∀ i, ρ (V q i) = ι (C (φ i) p k)) :
    (V.map ρ *ᵥ (coefficient ι ∘ z)) q = ι (C (s.combine hx l hc φ z) p k) := by
  let ev : s.Source hx l hc →ₗ[ℂ] ℂ :=
    (LinearMap.proj k).comp ((LinearMap.proj p).comp C)
  have hu : C (s.combine hx l hc φ z) p k = ∑ i, (z i : ℂ) * C (φ i) p k := by
    change ev (∑ i, (z i : ℂ) • φ i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul ev _ _
  rw [hu,map_sum]
  change ∑ i, ρ (V q i) * ι (z i) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv,map_mul,mul_comm]

variable [WeilData s.L]

def Prepared (ψ : s.Source hx l hc) : Prop :=
  Terminal.Ready ι (s.rowCompact hx 0) (s.factorHalf hx l hc) (s.diagram hx).input
    (m x / 2) ψ.val

include hι in
set_option maxHeartbeats 210000 in
theorem reads_columns (hs : ∀ i, Short.IsShort s.rawShort (φ i).val)
    {Z : Type} (V : Matrix Z (Fin r) (PadicAlgCl l.N))
    (he : ∀ z : Fin r → embValRing, s.Prepared hx l hc ι (s.combine hx l hc φ z) →
      ∀ q, Nonempty (DirectExpansion l.N (m x / 2) s.f (b a.Q x) ((V *ᵥ (coefficient ι ∘ z)) q))) :
    s.ReadsAt hx l hc ι V :=
  Terminal.reads_level ι hι (s.rowCompact hx 0) (s.factorHalf hx l hc)
    ((s.levels hx l hc).L 0) (s.diagram hx).input φ (fun i => (hs i).1 l.N) V he

end Colmez.ChosenBottom.Stage
