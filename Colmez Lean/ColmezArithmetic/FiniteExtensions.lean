import ColmezArithmetic.ExtensionHeight
import SharedLean.CM.DiagonalLattice

/-!
# A finite criterion for extending all diagonal maps

Only [E : ℚ] morphisms have to be extended in each direction. The
matrices for this test are invertible, so the complex maps in the
criterion are isogenies even when the period ideals are nonprincipal.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez.CMExponential
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {e : Fin n → E →ₐ[ℚ] L} {σ : L →+* ℂ} {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ Λ) (V : CMExponential B e σ Λ')

def ExtendsAt (d : diagonalMaps Λ Λ') : Prop :=
  ∃ f : A ⟶ B, IsAdditive f ∧ ∀ z, U.u z ≫ f = V.u (d.val * z)

set_option maxHeartbeats 800000 in
theorem extends_on_span {ι : Type} (d : ι → diagonalMaps Λ Λ')
    (hs : Submodule.span ℤ (Set.range d) = ⊤) (h : ∀ i, U.ExtendsAt V (d i)) :
    U.ExtendDiagonal V := by
  intro c hc
  let x : diagonalMaps Λ Λ' := ⟨c,hc⟩
  have hx : x ∈ Submodule.span ℤ (Set.range d) := hs.symm ▸ Submodule.mem_top
  change U.ExtendsAt V x
  clear_value x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact h i
  | zero =>
    refine ⟨0,?_,fun z => ?_⟩
    · apply isAdditive_of_universal
      simp [AddMonObj.comp_zero]
    · change U.u z ≫ 0 = V.u (0 * z)
      rw [zero_mul,map_zero,AddMonObj.comp_zero]
  | add x y _ _ h₁ h₂ =>
    obtain ⟨f,_,hf⟩ := h₁
    obtain ⟨g,_,hg⟩ := h₂
    refine ⟨f + g,isAdditive_add f g,fun z => ?_⟩
    change U.u z ≫ (f + g) = V.u ((x.val + y.val) * z)
    rw [AddMonObj.comp_add,hf,hg,add_mul,map_add]
  | smul a x _ h₁ =>
    obtain ⟨f,_,hf⟩ := h₁
    refine ⟨a • f,?_,fun z => ?_⟩
    · apply isAdditive_of_universal
      simp only [AddGrpObj.comp_zsmul,AddMonObj.add_comp,smul_add]
    change U.u z ≫ (a • f) = V.u ((a • x.val) * z)
    rw [AddGrpObj.comp_zsmul,hf,smul_mul_assoc,map_zsmul]

theorem finite_extensions (hd : 2 * n = Module.finrank ℚ E) :
    ∃ D : Module.Basis (Fin (Module.finrank ℚ E)) ℤ (diagonalMaps Λ Λ'),
      (∀ j i, (D j).val i ≠ 0) ∧ (U.ExtendDiagonal V ↔ ∀ j, U.ExtendsAt V (D j)) := by
  let := U.lattice
  let := V.lattice
  have hd' : 2 * Fintype.card (Fin n) = Module.finrank ℚ E := by rwa [Fintype.card_fin]
  obtain ⟨hf,hr⟩ := U.stable.diagonal_rank V.stable hd'
  let D := (Module.finBasis ℤ (diagonalMaps Λ Λ')).reindex (finCongr hr)
  exact ⟨D,fun j => U.stable.injective_diagonal V.stable hd' _ (D.ne_zero j),
    fun h j => h _ (D j).prop,U.extends_on_span V D D.span_eq⟩

end Colmez.CMExponential
