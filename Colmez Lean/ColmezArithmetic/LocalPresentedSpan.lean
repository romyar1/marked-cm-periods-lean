import ColmezArithmetic.LocalClassSpan
import ColmezArithmetic.TerminalBlockPoint

/-!
# Membership for a prescribed terminal representative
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

theorem integrated_of_expansion {r : ℕ} {ψ : X → ℂ} {f : X → ∀ i, S i}
    {T : TensorChain S r} (h : Fixed k T) (he : T = weighted r ψ f)
    (hfree : ∀ i < r, ∀ z, classAut stdRatPoints (K i) z = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hs : GaugeLe (p := p) 1 1 φ) (hw : ∀ z, IsIntegral ℤ (ψ z))
    (hf : ∀ t, ∀ i < r, SpanEntries (p := p) k A i (f t i))
    (g : ∀ i, Gf E (n i)) (q : Gf E (n r)) (hq : g r = q)
    (hg : q ∈ integralAbove (n r) p) (d : ℕ) (hd : r = d) :
    ∀ j, (integrated k T φ).val q j ∈ productSpan O A d := by
  subst T q d
  exact integrated_mem k A h hfree hφ hs hw hf g hg

end Colmez.LiftSum
