import ColmezArithmetic.TerminalWeights

/-!
# The source gauge at the terminal prime

The source has trivial determinant twist. Acting by the inverse of
the last diagonal multiplies each coordinate by the reciprocal
power prescribed by the corresponding tableaux. The remaining
integral change of basis preserves the unit ball.
-/
noncomputable section
open New Matrix Finset
open scoped Classical Matrix
namespace Colmez.Arch

variable {I n R F : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [CommRing R] [NormedField F] [IsUltrametricDist F]
    {κ : I → ℕ → ℕ}

def inverseLast (j₀ : n) (a : F) : Matrix n n F :=
  diagonal fun j => if j = j₀ then a⁻¹ else 1

omit [IsUltrametricDist F] in
theorem last_action (j₀ : n) (a : F) (v : WeylIndex n κ → F) (i : WeylIndex n κ) :
    (schur κ (fun _ : I => inverseLast j₀ a) *ᵥ v) i = (a ^ weight i j₀)⁻¹ * v i := by
  unfold inverseLast
  rw [schur_diagonal, mulVec_diagonal]
  simp [weight, prod_pow_eq_pow_sum]

theorem schur_unit_ball (φ : R →+* F) (hφ : ∀ a, ‖φ a‖ ≤ 1) (g : I → Matrix n n R)
    (v : WeylIndex n κ → F) (hv : ∀ i, ‖v i‖ ≤ 1) (i : WeylIndex n κ) :
    ‖(schur κ (fun t => (g t).map φ) *ᵥ v) i‖ ≤ 1 := by
  rw [schur_map FitsRanks.refl]
  exact (ultra_mulVec_le _ _ zero_le_one zero_le_one (fun _ _ => hφ _) hv i).trans_eq (one_mul _)

theorem source_test (φ : R →+* F) (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (a : R) (ha : φ a ≠ 0) (g : I → Matrix n n R) (j₀ : n) (v : WeylIndex n κ → R)
    (hv : ∀ i, a ^ weight i j₀ ∣ v i) (i : WeylIndex n κ) :
    ‖(schur κ (fun t => (g t).map φ * inverseLast j₀ (φ a)) *ᵥ (φ ∘ v)) i‖ ≤ 1 := by
  rw [schur_mul_left FitsRanks.refl, ← mulVec_mulVec]
  refine schur_unit_ball φ hφ g _ (fun j => ?_) i
  rw [last_action, Function.comp_apply]
  obtain ⟨y, hy⟩ := hv j
  rw [hy, map_mul, map_pow, inv_mul_cancel_left₀ (pow_ne_zero _ ha)]
  exact hφ y

/-- A divisibility test at a single representative suffices at all
points obtained from it by integral reindexing and a unit scalar. -/
theorem source_classes {C X : Type} (φ : R →+* F) (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (a : R) (ha : φ a ≠ 0) (j₀ : n) (v : C × WeylIndex n κ → R)
    (w : X → WeylIndex n κ → F)
    (hw : ∀ x, ∃ (c : C) (g : I → Matrix n n R) (u : F), ‖u‖ = 1 ∧
      w x = u • (schur κ (fun t => (g t).map φ * inverseLast j₀ (φ a)) *ᵥ
        fun i => φ (v (c, i))))
    (hv : ∀ i, a ^ weight i.2 j₀ ∣ v i) (x : X) (i : WeylIndex n κ) :
    ‖w x i‖ ≤ 1 := by
  obtain ⟨c, g, u, hu, he⟩ := hw x
  rw [he, Pi.smul_apply, norm_smul, hu, one_mul]
  exact source_test φ hφ a ha g j₀ (fun j => v (c, j)) (fun j => hv (c, j)) i

end Colmez.Arch
