import ColmezArithmetic.TerminalOrdinary
import ColmezArithmetic.TerminalAdelicTest

/-!
# Exact coordinates of the source divisibility test

A representative of each double coset is chosen by simultaneous
approximation. At that representative the dual integral structure
has integral coefficients, and the full diagonal acts on each
coordinate by one inverse power of the terminal prime.
-/
noncomputable section
open New New.Space New.Gf New.IsSplitLevel NumberField Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {N : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [Λ : IsSplitLevel (weightPlaces E ι) N]
    (i : n ⊕ Unit ≃ R) (S : Finset (FinPlace E))
    {κ : InfinitePlace E → ℕ → ℕ} [PadicPlace N] (hι : ιₚ = complexToCp ι)

local notation "Pₜ" => weightPlaces E ι
local notation "b₀" => basis (P := Pₜ) i S
local notation "D₀" => basis (P := Pₜ) i Pₜ

include hι in
theorem full_test (v : WeylIndex R κ → ℂ) (z : WeylIndex R κ → embValRing)
    (hz : ∀ q, (z q : ℂ) = v q)
    (hd : ∀ q, (N : embValRing) ^ Arch.weight q (i (.inr ())) ∣ z q) :
    weylGauge κ 0 D₀ v ≤ 1 := by
  rw [full_gauge ι i hι]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q => ?_
  obtain ⟨u,hu⟩ := hd q
  rw [Arch.last_action,Function.comp_apply,← hz,hu]
  have hn : (N : ℂ_[N]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero
  change ‖((N : ℂ_[N]) ^ Arch.weight q (i (.inr ())))⁻¹ *
    ιₚ (algebraMap embValRing ℂ ((N : embValRing) ^ Arch.weight q (i (.inr ())) * u))‖ ≤ 1
  simp only [map_mul,map_pow,
    map_natCast,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]
  exact u.property

omit [PadicPlace N] in
theorem dual_right : dualBasis (P := Pₜ) i S = b₀ * D₀⁻¹ := by
  simp [dualBasis,basis,diagNInv]

abbrev gaugeSpace (K : Subgroup (Gf E R)) (κ : InfinitePlace E → ℕ → ℕ) (b : Gf E R) :=
  integralFormsAt (levelSpace (algFormRep κ 0) K) b

variable (K : Subgroup (Gf E R)) (κ)

include hι in
set_option maxHeartbeats 1300000 in
theorem gauge_coordinates (hk : ∀ k : K, b₀⁻¹ * k.val * b₀ ∈ integralAbove R N) :
    ∃ u : (StdClasses K × WeylIndex R κ) →
      gaugeSpace K κ (dualBasis (P := Pₜ) i S) →ₗ[embValRing] embValRing,
    ∀ z : gaugeSpace K κ (dualBasis (P := Pₜ) i S),
      (∀ a, (N : embValRing) ^ Arch.weight a.2 (i (.inr ())) ∣ u a z) →
        z.val ∈ gaugeSpace K κ b₀ := by
  rw [dual_right]
  choose γ hγ hD using simultaneous_rep b₀ D₀ N
  let r (c : StdClasses K) := stdEmbFin (γ c.out) * c.out
  let u (a : StdClasses K × WeylIndex R κ) :
      gaugeSpace K κ (b₀ * D₀⁻¹) →ₗ[embValRing] embValRing :=
    { toFun z := ⟨z.val.val (r a.1) a.2,
        (weylGauge_le_one_iff _ (hγ a.1.out)).mp (z.prop.2 (r a.1)) a.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨u,fun z hz => ⟨z.prop.1,gauge_of_classes K b₀ D₀ hk γ hD z.prop.1 ?_⟩⟩
  intro c
  exact full_test ι i hι _ (fun q => u (c,q) z) (fun _ => rfl) (fun q => hz (c,q))

end Colmez.Terminal
