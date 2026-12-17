import ColmezArithmetic.TerminalAdelicMatrix

/-!
# The split terminal test, independently of a particular choice of coordinates

For each list one may choose the extension of the coefficient-field
embedding, the complementary split half and an ordering of the rows.
The ambient representation and the level are fixed.
-/
noncomputable section
open New New.Space New.Gf New.IsSplitLevel NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {E R Z : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
    {N : ℕ} [Fact N.Prime] (K : Subgroup (Gf E R)) (κ : InfinitePlace E → ℕ → ℕ)
    {r t A x b f : ℕ} (V : Matrix Z (Fin r) (PadicAlgCl N))

def SplitTest (t f b : ℕ) : Prop :=
  ∃ (_ : WeilData E) (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (ι : ℂ ≃+* PadicAlgCl N) (_ : PadicPlace N) (_ : IsSplitLevel (weightPlaces E ι) N)
      (i : n ⊕ Unit ≃ R) (S : Finset (FinPlace E)) (_ : IsSplitLevel S N),
    ιₚ = complexToCp ι ∧
    (∀ k ∈ K, k ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) k) ∧
    (∀ k ∈ supportedOn R (weightPlaces E ι), k ∈ stdLevel E R →
      MarkedRow S (i (.inr ())) k → k ∈ K) ∧
    Reading ι i S K κ t f b V

variable [Fintype (StdClasses K)]

set_option maxHeartbeats 650000 in
theorem split_charge (ht : 0 < t) (hA : A ≤ f) (hx : x ≤ Fintype.card R)
    (hw : ∀ q : WeylIndex R κ, ∑ j, Arch.weight q j = A * (x * b))
    (h : SplitTest K κ V t f b) :
    Charge (Fintype.card (StdClasses K × WeylIndex R κ)) t f b V := by
  obtain ⟨w,n,fn,dn,ι,P,Λ,i,S,hS,hι,hk,hl,he⟩ := h
  exact adelic_matrix ι hι i S K κ hk hl ht hA hx hw V he

end Colmez.Terminal
