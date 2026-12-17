import ColmezArithmetic.TerminalCoordinates
import ColmezArithmetic.TerminalUpGauge
import ColmezArithmetic.TerminalValuationClear

/-!
# Integral forms at the two terminal lattices

The coefficient ring is the full valuation ring of the specified
embedding. The level and the diagonal coordinate test concern the
same space of forms. No discrete valuation on the complex numbers
or field of definition of their values is required.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Gf NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {N : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [PadicPlace N] (hι : ιₚ = complexToCp ι)

abbrev coefficient : embValRing →+* PadicAlgCl N :=
  ι.toRingHom.comp (algebraMap embValRing ℂ)

include hι in
theorem coefficient_bound (x : embValRing) : ‖coefficient ι x‖ ≤ 1 := by
  change ‖ι x.val‖ ≤ 1
  rw [← PadicComplex.norm_extends N]
  have h : ‖ιₚ x.val‖ ≤ 1 := x.prop
  rw [hι] at h
  exact h

variable [Λ : IsSplitLevel (weightPlaces E ι) N] (i : n ⊕ Unit ≃ R)
    (S : Finset (FinPlace E)) [hS : IsSplitLevel S N]
    (K : Subgroup (Gf E R)) (κ : InfinitePlace E → ℕ → ℕ)

local notation "Pₜ" => weightPlaces E ι
local notation "b₀" => basis (P := Pₜ) i S
local notation "d₀" => dualBasis (P := Pₜ) i S

include hS hι in
set_option maxHeartbeats 1100000 in
theorem adelic_coordinates
    (hk : ∀ k ∈ K, k ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) k) :
    ∃ u : (StdClasses K × WeylIndex R κ) → gaugeSpace K κ d₀ →ₗ[embValRing] embValRing,
    ∀ z : gaugeSpace K κ d₀,
      (∀ a, (N : embValRing) ^ Arch.weight a.2 (i (.inr ())) ∣ u a z) →
        z.val ∈ gaugeSpace K κ b₀ := by
  apply gauge_coordinates ι i S κ hι K
  intro k
  exact project_integral (P := Pₜ) i _ _ (project_mem i hk k)

variable [WeilData E]

abbrev adelicUp : Module.End embValRing (AlgForm R κ 0) :=
  (upOperator (formRep i b₀ κ 0 Pₜ)).restrictScalars embValRing

include hS in
set_option maxHeartbeats 950000 in
theorem adelic_transfer
    (hk : ∀ k ∈ K, k ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) k)
    (hl : ∀ k ∈ supportedOn R Pₜ, k ∈ stdLevel E R → MarkedRow S (i (.inr ())) k → k ∈ K)
    (φ : AlgForm R κ 0) (hφ : φ ∈ gaugeSpace K κ b₀) :
    adelicUp ι i S κ φ ∈ gaugeSpace K κ d₀ :=
  ⟨up_preserves i hk hl hφ.1,up_gauge i S hφ.2⟩

end Colmez.Terminal
