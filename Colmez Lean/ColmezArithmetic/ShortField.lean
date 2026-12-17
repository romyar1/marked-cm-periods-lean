import ColmezArithmetic.ShortAlgebraic
import Lib.General.NumberTheory.TotallyRealBase

/-!
# A number field of definition for an entire family of short forms

Adjoin the finitely many coordinates at class representatives and
take the compositum with the normal closure of the CM field. The
rational change-of-representative matrices have entries in this same
field, even with determinant twists.
-/

noncomputable section
open New New.Space NumberField Matrix Finset
open scoped Classical Matrix
namespace Colmez.Short
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)}

theorem weight_mem {L : IntermediateField ℚ ℂ} (hL : galoisClosureC E ≤ L)
    (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ) (hv : ∀ i, v i ∈ L) (j : WeylIndex n κ) :
    (stdSpace E n).weightRep κ e γ v j ∈ L := by
  rw [stdSpace_weightRep_apply, mulVec, dotProduct]
  apply sum_mem
  intro i _
  refine L.mul_mem ?_ (hv i)
  apply weylRep_entry_mem L.toSubring
  intro τ
  rw [mem_intGL, ← map_inv]
  exact ⟨fun _ _ => hL (mem_galoisClosureC E ((Φ τ).comp (starRingEnd E)) _),
    fun _ _ => hL (mem_galoisClosureC E ((Φ τ).comp (starRingEnd E)) _)⟩

theorem all_values {L : IntermediateField ℚ ℂ} (hL : galoisClosureC E ≤ L) (φ : Level K κ e)
    (hr : ∀ (c : StdClasses K) i, φ.val.val c.out i ∈ L) (g : Gf E n) (j : WeylIndex n κ) :
    φ.val.val g j ∈ L := by
  obtain ⟨c, γ, k, rfl⟩ := exists_eq_map_mul_rep_mul (stdSpace E n).embFin K Quot.out_eq g
  rw [levelSpace_smoothFormRep_apply φ.property, MonoidHom.one_apply, one_smul]
  exact weight_mem hL γ _ (hr c) j

variable [IsLevel K] {I : Type} [Finite I]

theorem common_field {B : ℝ} (φ : I → Level K κ e)
    (h : ∀ i, IsShort B (φ i).val) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ galoisClosureC E ≤ L ∧
      ∀ i g j, (φ i).val.val g j ∈ L := by
  let x : I × StdClasses K × WeylIndex n κ → ℂ :=
    fun u => (φ u.1).val.val u.2.1.out u.2.2
  let F := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨⟨i,c,j⟩, rfl⟩
    exact ((h i).algebraic c.out j).isIntegral)
  let : NumberField F := {}
  let L := galoisClosureC E ⊔ galoisClosureC F
  have he : galoisClosureC E ≤ L := le_sup_left
  have hf : galoisClosureC F ≤ L := le_sup_right
  let : NumberField L := {}
  refine ⟨L, inferInstance, inferInstance, he, fun i => all_values he (φ i) ?_⟩
  intro c j
  have hx : (φ i).val.val c.out j ∈ F := IntermediateField.subset_adjoin ℚ _ ⟨(i,c,j), rfl⟩
  exact hf (mem_galoisClosureC F F.val.toRingHom ⟨_, hx⟩)

end Colmez.Short
