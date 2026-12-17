import Colmez.EvaluationIndex
import Colmez.EvaluationFourier
import Colmez.EvaluationPadic
import Mathlib.Data.ZMod.Basic

/-!
# Section 10. The terminal lattice estimate

The remaining representation-theoretic inputs are explicit. One needs
the direct class-sum identity for each evaluated entry and integrality
of the modes given by translated vacua. The number of terms in this
identity is unrestricted.
-/

noncomputable section

namespace Colmez

open Matrix IsDiscreteValuationRing
open scoped Matrix Classical ENat

/-- Data of a class-sum expansion after passing the gluing operator to
the source. A single type `X` can be taken to be the disjoint union of
the edge domains. The finite set of summation indices may also absorb
the pure tensor indices. -/
structure DirectExpansion (N : ℕ) [Fact N.Prime] (t f b : ℕ) (z : PadicAlgCl N) where
  X : Type
  terms : ℕ
  width : Fin (2 * t) → ℕ
  width_le : ∀ j, width j ≤ b
  ψ : AddChar (Fin f → ZMod N) (PadicAlgCl N)
  nontrivial : ∀ p, ∃ x, ψ (Pi.single p x) ≠ 1
  integral : Fin (2 * t) → Set X
  column : ∀ j, X → Fin (width j) → Fin f → ZMod N
  last : ∀ j, Fin (width j) → Fin f → ZMod N
  lift : Fin terms → Fin (2 * t) → (X → PadicAlgCl N) →ₗ[PadicAlgCl N] PadicAlgCl N
  vacuum : ∀ i j y, ‖lift i j (columnMode ψ (integral j) (column j) y)‖ ≤ 1
  coeff : Fin terms → PadicAlgCl N
  coeff_le : ∀ i, ‖coeff i‖ ≤ 1
  pairScalar : ℕ → PadicAlgCl N
  pair_le : ∀ j < t, ‖pairScalar j‖ ≤ (N : ℝ) ^ (2 * f * b)
  γ : ℕ → PadicAlgCl N
  gamma_le : ∀ j < 2 * t, ‖γ j‖ ≤ 1
  middleRank : ℕ → ℕ
  identity : z =
    (∏ j ∈ Finset.range t, pairScalar j * (((N ^ middleRank j - 1) ^ f : ℕ) : PadicAlgCl N) *
      ∏ i ∈ Finset.range (2 * j + 2), γ i) *
    ∑ i, coeff i * ∏ j, lift i j (columnDatum (PadicAlgCl N) (integral j) (column j) (last j))

/-- For `m = 2t`, one factor `N^(m f b)` comes from the scalar, and the
other from all the direct lifts together. -/
theorem DirectExpansion.norm_le {N : ℕ} [Fact N.Prime] {t f b : ℕ} {z : PadicAlgCl N}
    (d : DirectExpansion N t f b z) :
    ‖z‖ ≤ (N : ℝ) ^ (2 * (2 * t) * f * b) := by
  conv_lhs => rw [d.identity]
  refine glued_chain_norm_le Finset.univ d.coeff
    (fun i j => d.lift i j (columnDatum _ (d.integral j) (d.column j) (d.last j)))
    _ (Nat.cast_nonneg N) (fun i _ => d.coeff_le i) ?_ ?_
  · intro i _ j
    simpa only [Fintype.card_fin] using
      column_lift_padic_le N (ZMod.card N) d.ψ d.nontrivial (d.integral j) (d.column j)
        (d.last j) (d.lift i j) (d.vacuum i j) (b := b) (by simpa using d.width_le j)
  · exact glued_scalar_norm_le t f b d.pairScalar d.γ
      (fun j => (N ^ d.middleRank j - 1) ^ f) d.pair_le d.gamma_le

variable {R M E I J Y : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E] [Fintype I] [Fintype J]

/-- Simultaneous index and output estimates. Here `M` is the integral
source, `D` the larger lattice, `L` the adapted lattice and `C` the list of
evaluation entries to be controlled. The list may be infinite. -/
theorem terminal_lattice (N : ℕ) [Fact N.Prime] (f : M →ₗ[R] E)
    (U : Module.End R E) (L D : Submodule R E) (hf : ∀ x, f x ∈ D)
    (hU : ∀ x ∈ L, U x ∈ D) (u : I → D →ₗ[R] R) (w : I → J → ℕ) (j₀ : J)
    {t A x b F : ℕ} (ht : 0 < t) (hA : A ≤ F) (hx : x ≤ Fintype.card J)
    (hw : ∀ i, ∑ j, w i j = A * (x * b))
    (hsym : ∀ j, ∃ e : Equiv.Perm I, ∀ i, w i j = w (e i) j₀)
    (hh : ∀ z : D, (∀ i, (N : R) ^ w i j₀ ∣ u i z) → (z : E) ∈ L)
    (C : M → Y → PadicAlgCl N)
    (hexp : ∀ z, (U ^ t) (f z) ∈ L → ∀ y, Nonempty (DirectExpansion N t F b (C z y))) :
    ∃ S : Submodule R M,
      Module.length R (M ⧸ S) ≤ ↑(Fintype.card I * (2 * t) * F * b) * addVal R (N : R) ∧
      ∀ z ∈ S, ∀ y, ‖C z y‖ ≤ (N : ℝ) ^ (2 * (2 * t) * F * b) := by
  have h := terminal_index f U L D hf hU (N : R) u w j₀ (m := 2 * t) (by omega)
    hA hx hw hsym hh
  dsimp only at h
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  refine ⟨terminalTests f U L (t + 1), h.1, ?_⟩
  intro z hz y
  exact (hexp z (h.2 z hz) y).some.norm_le


local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

/-- Convert the DVR length bound to the normalization in the number-field
product formula. This uses the norm of the rational prime itself to remove
the ramification factor in the colength. -/
theorem terminal_length_cost [CharZero R] (N : Nat.Primes) (φ : R →+* PadicAlgCl N.val)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ y : R, y ≠ 0 → ‖φ y‖ = Real.exp (-((addVal R y).toNat : ℝ) * δ))
    {d : ℕ} {l : ℕ∞} (hl : l ≤ ↑d * addVal R (N.val : R)) :
    l < ⊤ ∧ (l.toNat : ℝ) * δ ≤ d * Real.log N.val := by
  have hN : (N.val : R) ≠ 0 := Nat.cast_ne_zero.mpr N.property.ne_zero
  have hfin : addVal R (N.val : R) ≠ ⊤ := mt addVal_eq_top_iff.mp hN
  have hfin' : ↑d * addVal R (N.val : R) ≠ ⊤ := by
    generalize addVal R (N.val : R) = e at hfin ⊢
    lift e to ℕ using hfin
    rw [← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  have hnorm : ((addVal R (N.val : R)).toNat : ℝ) * δ = Real.log N.val := by
    have h := hφ N.val hN
    rw [map_natCast, neg_mul, Real.exp_neg, ← PadicAlgCl.valuation_coe,
      PadicAlgCl.valuation_p] at h
    apply Real.exp_injective
    rw [Real.exp_log (Nat.cast_pos.mpr N.property.pos)]
    simpa using congrArg Inv.inv h.symm
  refine ⟨lt_of_le_of_lt hl (lt_top_iff_ne_top.mpr hfin'), ?_⟩
  have ht := ENat.toNat_le_toNat hl hfin'
  simp at ht
  rw [← hnorm, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hδ

/-- Construct both clearing matrices with the precise terminal charge.
The comparison with the direct expansion is an identity of coordinates.
No norm or determinant bound on the resulting evaluations is assumed. -/
theorem TerminalClearing.of_direct {K Z : Type*} [Field K] [Fintype Z] [CharZero R]
    {r : ℕ} (c : K →+* K) (G : Matrix Z Z K) (V : Matrix Z (Fin r) K)
    (N : Nat.Primes) (φ : R →+* PadicAlgCl N.val) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ y : R, y ≠ 0 → ‖φ y‖ = Real.exp (-((addVal R y).toNat : ℝ) * δ))
    (f : M →ₗ[R] E) (U : Module.End R E) (L D : Submodule R E) (hf : ∀ x, f x ∈ D)
    (hU : ∀ x ∈ L, U x ∈ D) (u : I → D →ₗ[R] R) (w : I → J → ℕ) (j₀ : J)
    {t A x b F : ℕ} (ht : 0 < t) (hA : A ≤ F) (hx : x ≤ Fintype.card J)
    (hw : ∀ i, ∑ j, w i j = A * (x * b))
    (hsym : ∀ j, ∃ e : Equiv.Perm I, ∀ i, w i j = w (e i) j₀)
    (hh : ∀ z : D, (∀ i, (N.val : R) ^ w i j₀ ∣ u i z) → (z : E) ∈ L)
    (C : M → Y → PadicAlgCl N.val)
    (hexp : ∀ z, (U ^ t) (f z) ∈ L → ∀ y, Nonempty (DirectExpansion N.val t F b (C z y)))
    (heval : ∀ ι : K →+* PadicAlgCl N.val, ∃ (P : Matrix Z Z K)
        (g₁ g₂ : (Fin r → R) →ₗ[R] M) (y₁ y₂ : Z → Y),
      (P.map c)ᵀ * G * P = G ∧
      (∀ a i, ((P * V).map (ι.comp c) *ᵥ (φ ∘ a)) i = C (g₁ a) (y₁ i)) ∧
      (∀ a i, ((P * V).map ι *ᵥ (φ ∘ a)) i = C (g₂ a) (y₂ i))) :
    TerminalClearing c G V N (2 * t * F * b * Real.log N.val)
      (Fintype.card I * (2 * t * F * b * Real.log N.val)) := by
  obtain ⟨S, hs, hC⟩ := terminal_lattice N.val f U L D hf hU u w j₀ ht hA hx hw hsym hh C hexp
  obtain ⟨hfin, hcost⟩ := terminal_length_cost N φ hδ hφ hs
  have hp : (N.val : ℝ) ^ (2 * (2 * t) * F * b) =
      Real.exp (2 * (2 * t * F * b * Real.log N.val)) := by
    conv_lhs => rw [← Real.exp_log (Nat.cast_pos.mpr N.property.pos), ← Real.exp_nat_mul]
    push_cast
    ring_nf
  refine TerminalClearing.of_lattice c G V N S hfin hδ ?_ ?_
  · push_cast at hcost
    convert hcost using 1
    ring
  intro ι
  obtain ⟨P, g₁, g₂, y₁, y₂, hP, h₁, h₂⟩ := heval ι
  refine ⟨P, φ, g₁, g₂, hP, hφ, ?_, ?_⟩
  · intro a ha i
    rw [h₁, ← hp]
    exact hC _ ha _
  · intro a ha i
    rw [h₂, ← hp]
    exact hC _ ha _

end Colmez
