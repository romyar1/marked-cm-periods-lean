import ColmezArithmetic.TerminalJetEntries
import SharedLean.ProductSpan

/-!
# The nonterminal path as a span of products

The representatives chosen in the class sum need not be integral.
Weak approximation at each internal vertex changes both incident
edges by the same rational element, cancelling the intermediate
weight action exactly.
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

theorem span_matrix {I J : Type} [DecidableEq I] [Fintype I]
    {r : ℕ} (B : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (hB : ∀ i j, B (Pi.single i 1) j ∈ span O (A r))
    (v : I → ℂ) (hv : ∀ i, v i ∈ productSpan O A r) (j : J) :
    B v j ∈ productSpan O A (r+1) := by
  have he : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  nth_rw 1 [he]
  rw [map_sum,Finset.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact productSpan.step_span (hv i) (hB i j)

def SpanEntries (r : ℕ) (d : S r) : Prop :=
  ∀ g ∈ integralAbove (E := E) (n r) p, ∀ h ∈ integralAbove (n (r+1)) p,
    ∀ j u, (k r).jetMap ((k r).ω (g,h) d) (Pi.single j 1) u ∈ span O (A r)

variable (f : ∀ i, S i) (φ : AlgForm (n 0) κ (e 0)) (q : ∀ i, Gf E (n i))

set_option maxHeartbeats 750000 in
theorem path_moved_mem (hφ : ∀ g ∈ integralAbove (E := E) (n 0) p, ∀ j, φ.val g j ∈ O)
    (r : ℕ) (hf : ∀ i < r, SpanEntries (p := p) k A i (f i))
    (δ : U (stdSpace E (n r)).J) (hδ : stdEmbFin δ * q r ∈ integralAbove (n r) p) :
    ∀ j, (stdSpace E (n r)).weightRep κ (e r) δ (path k f φ q r) j ∈ productSpan O A r := by
  unfold path
  induction r with
  | zero =>
    rw [compUpTo_zero_apply,← φ.prop.2]
    exact fun j => productSpan.base A (hφ _ hδ j)
  | succ r ih =>
    obtain ⟨γ,hγ,_⟩ := exists_mul_mem_integralAbove p (q r) 1
    rw [compUpTo_succ_apply,← (k r).equivariant γ δ,Kernel.omega_omega,Prod.mk_mul_mk]
    exact span_matrix A _ (hf r r.lt_succ_self _ hγ _ hδ) _
      (ih (fun i hi => hf i (by omega)) γ hγ)

theorem path_mem (hφ : ∀ g ∈ integralAbove (E := E) (n 0) p, ∀ j, φ.val g j ∈ O)
    (r : ℕ) (hf : ∀ i < r, SpanEntries (p := p) k A i (f i))
    (hq : q r ∈ integralAbove (n r) p) :
    ∀ j, path k f φ q r j ∈ productSpan O A r := by
  simpa using path_moved_mem k A f φ q hφ r hf 1 (by simpa)

end Colmez.LiftSum
