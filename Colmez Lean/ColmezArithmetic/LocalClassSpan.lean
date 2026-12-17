import ColmezArithmetic.LocalPathSpan
import ColmezArithmetic.SeparationLiftTensor

/-!
# A finite integral expansion of the full tensor

Joint invariance and freeness give all class tuples with coefficient one.
The output is a finite linear combination of products of edge entries.
-/
noncomputable section
open New New.Kernel NumberField Finset Submodule SharedLean
open scoped Classical
namespace Colmez.LiftSum
variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))}
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))
    {p : ℕ} [Fact p.Prime] [PadicPlace p]

variable (A : ℕ → Set ℂ)
local notation "O" => ValuationSubring.toSubring (embValRing (p := p))


variable [∀ i, IsLevel (K i)] {X : Type} [Fintype X]

theorem integrated_mem {r : ℕ} {ψ : X → ℂ} {f : X → ∀ i, S i}
    (h : Fixed k (weighted r ψ f))
    (hfree : ∀ i < r, ∀ z, classAut stdRatPoints (K i) z = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hs : GaugeLe (p := p) 1 1 φ) (hw : ∀ z, IsIntegral ℤ (ψ z))
    (hf : ∀ t, ∀ i < r, SpanEntries (p := p) k A i (f t i))
    (g : ∀ i, Gf E (n i)) (hg : g r ∈ integralAbove (n r) p) :
    ∀ j, (integrated k (weighted r ψ f) φ).val (g r) j ∈ productSpan O A r := by
  have h₀ (u : Gf E (n 0)) (hu : u ∈ integralAbove (n 0) p) : ∀ j, φ.val u j ∈ O := by
    exact (weylGauge_le_one_iff (e := e 0) (φ.val u) hu).mp (by simpa using hs u)
  intro j
  change (LinearMap.proj j : (WeylIndex (n r) κ → ℂ) →ₗ[ℂ] ℂ) ((integrated k (weighted r ψ f) φ).val (g r)) ∈ _
  rw [expand_tensor k h _ hfree hφ g]
  refine sum_mem fun c _ => sum_mem fun t _ => ?_
  have hw' : ψ t ∈ O := norm_le_one_of_isIntegral ιₚ (hw t)
  have hq : points c g r ∈ integralAbove (n r) p := by simpa [points]
  exact smul_mem _ (⟨ψ t,hw'⟩ : O) (path_mem k A (f t) φ (points c g) h₀ r (hf t) hq j)

end Colmez.LiftSum
