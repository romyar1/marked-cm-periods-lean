import ColmezArithmetic.TerminalAdelicClear

/-!
# One list at one terminal embedding

Every use of this bound chooses its own extension to the complex
numbers. Thus the source lattice may change between the two readings
of a single algebraic Gram matrix.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {N : ℕ} [hN : Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [PadicPlace N] (hι : ιₚ = complexToCp ι)
    [Λ : IsSplitLevel (weightPlaces E ι) N] (i : n ⊕ Unit ≃ R)
    (S : Finset (FinPlace E)) [hS : IsSplitLevel S N]
    (K : Subgroup (Gf E R)) [Fintype (StdClasses K)] (κ : InfinitePlace E → ℕ → ℕ)
    {Z : Type} {r t A x b f : ℕ}

local notation "Pₜ" => weightPlaces E ι
local notation "b₀" => basis (P := Pₜ) i S
local notation "d₀" => dualBasis (P := Pₜ) i S

def Reading (t f b : ℕ) (V : Matrix Z (Fin r) (PadicAlgCl N)) : Prop :=
  Evaluates ⟨N,hN.out⟩ (coefficient ι) (gaugeSpace K κ b₀) (gaugeSpace K κ d₀)
      (adelicUp ι i S κ) t f b V

def Charge (d t f b : ℕ) (V : Matrix Z (Fin r) (PadicAlgCl N)) : Prop :=
  ∃ C : Matrix (Fin r) (Fin r) (PadicAlgCl N),
      Real.exp (-((d : ℝ) *
        (2 * (t : ℝ) * f * b * Real.log N))) ≤ ‖C.det‖ ∧
      ∀ a j, ‖(V * C) a j‖ ≤ Real.exp (2 * (2 * (t : ℝ) * f * b * Real.log N))

include hS hι in
set_option maxHeartbeats 1000000 in
theorem adelic_matrix
    (hk : ∀ k ∈ K, k ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) k)
    (hl : ∀ k ∈ supportedOn R Pₜ, k ∈ stdLevel E R → MarkedRow S (i (.inr ())) k → k ∈ K)
    (ht : 0 < t) (hA : A ≤ f) (hx : x ≤ Fintype.card R)
    (hw : ∀ q : WeylIndex R κ, ∑ j, Arch.weight q j = A * (x * b))
    (V : Matrix Z (Fin r) (PadicAlgCl N))
    (he : Reading ι i S K κ t f b V) :
    Charge (Fintype.card (StdClasses K × WeylIndex R κ)) t f b V := by
  unfold Charge
  obtain ⟨u,hh⟩ := adelic_coordinates ι hι i S K κ hk
  have hU := adelic_transfer ι i S K κ hk hl
  let w := fun q : StdClasses K × WeylIndex R κ => Arch.weight q.2
  let j₀ := i (.inr ())
  have hs (j : R) : ∃ e : Equiv.Perm (StdClasses K × WeylIndex R κ), ∀ q, w q j = w (e q) j₀ := by
    obtain ⟨e,he⟩ := Arch.weight_permutation κ j j₀
    exact ⟨Equiv.prodCongr (.refl _) e,fun q => he q.2⟩
  have hd := weighted_steps (gaugeSpace K κ b₀) (gaugeSpace K κ d₀) (adelicUp ι i S κ) hU
    (N : embValRing) w j₀ u hh ht hA hx (fun q => hw q.2) hs
  have heq : (Fintype.card (StdClasses K × WeylIndex R κ) : ℝ) * (2 * (t : ℝ) * f * b * Real.log N) =
      ((Fintype.card (StdClasses K × WeylIndex R κ) * (2*t) * f * b : ℕ) : ℝ) * Real.log N := by
    push_cast
    ring
  rw [heq]
  exact evaluation_matrix ⟨N,hN.out⟩ (coefficient ι) (coefficient_bound ι hι) hd he

end Colmez.Terminal
