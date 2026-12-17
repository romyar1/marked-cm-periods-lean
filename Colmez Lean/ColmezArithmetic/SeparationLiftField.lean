import ColmezArithmetic.ShortField

/-!
# One normal field for finitely many smooth algebraic forms

Each form has its own open right stabilizer. Intersect it with the
standard compact subgroup and adjoin the coordinates of the finitely
many resulting class representatives. The rational weight matrices
introduce only elements of the normal closure of the CM field.
-/

noncomputable section
open New New.Space NumberField Matrix Finset
open scoped Classical Matrix
namespace Colmez.LiftSum
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {I : Type} [Finite I] (φ : I → AlgForm n κ e)

theorem common_field {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]
    (hL : galoisClosureC E ≤ L) (h : ∀ i g j, IsAlgebraic ℚ ((φ i).val g j)) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ IsGalois ℚ F ∧ L ≤ F ∧
      ∀ i g j, (φ i).val g j ∈ F := by
  let K (i : I) := rightStabilizer (φ i).val ⊓ stdLevel E n
  have hk (i : I) : IsLevel (K i) := by
    have ho : (rightStabilizer (φ i).val).IsOpen := (φ i).property.1
    exact ⟨inf_le_right, ho.inter isOpen_stdLevel⟩
  let x : (Σ i, StdClasses (K i) × WeylIndex n κ) → ℂ :=
    fun u => (φ u.1).val u.2.1.out u.2.2
  let A := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ A := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨⟨i,c,j⟩,rfl⟩
    exact (h i c.out j).isIntegral)
  let : NumberField A := {}
  let F := L ⊔ galoisClosureC A
  have hF : L ≤ F := le_sup_left
  have hA : galoisClosureC A ≤ F := le_sup_right
  let : NumberField F := {}
  refine ⟨F,inferInstance,inferInstance,hF,fun i g j => ?_⟩
  obtain ⟨c,γ,k,rfl⟩ := exists_eq_map_mul_rep_mul (stdSpace E n).embFin (K i) Quot.out_eq g
  have ht : (k : Gf E n) ∈ rightStabilizer (φ i).val := k.property.1
  rw [mem_rightStabilizer.mp ht, (φ i).property.2 γ]
  refine Short.weight_mem (hL.trans hF) γ _ (fun j => ?_) j
  have hv : (φ i).val c.out j ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨⟨i,c,j⟩,rfl⟩
  exact hA (mem_galoisClosureC A A.val.toRingHom ⟨_,hv⟩)

end Colmez.LiftSum
