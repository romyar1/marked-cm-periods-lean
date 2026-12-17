import ColmezArithmetic.RankScalar
import ColmezArithmetic.RankScalarIndex

/-!
# Exact dimension of the scalar-fixed space

For a free level and a free enlargement by one central scalar,
the kernel of the scalar difference is exactly the space of the
enlarged level. The index and dimension formulas are equalities.
-/

noncomputable section

open New New.Space NumberField Module Subgroup Submodule

namespace Colmez.RankScalar

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) (K : Subgroup (Gf E n))

theorem scalar_index {z : unitary (𝔸f E)} {d : ℕ}
    (hord : ∀ i : ℕ, scalarFin n z ^ i ∈ K ↔ d ∣ i) :
    K.relIndex (K ⊔ zpowers (scalarFin n z)) = d := by
  refine relIndex_zpowers K (mem_normalizer_iff'.mpr fun g ↦ ?_) hord
  rw [(New.Seesaw.commute_scalarFin g).eq]

theorem fixed_eq (z : unitary (𝔸f E)) :
    Submodule.map (levelSpace (algFormRep κ e) K).subtype
        (LinearMap.ker (difference (V := levelSpace (algFormRep κ e) K) (operator κ e K z))) =
      levelSpace (algFormRep κ e) (K ⊔ zpowers (scalarFin n z)) := by
  refine le_antisymm (map_le_iff_le_comap.mpr fun f hf ↦ ?_) ?_
  · exact fixed_mem κ e K (sub_eq_zero.mp (LinearMap.mem_ker.mp hf)).symm
  intro f hf
  have hk : f ∈ levelSpace (algFormRep κ e) K := mem_levelSpace.mpr fun g ↦
    mem_levelSpace.mp hf ⟨g.val, (show K ≤ K ⊔ zpowers (scalarFin n z) from le_sup_left) g.prop⟩
  have he : algFormRep κ e (scalarFin n z) f = f := by
    simpa only [MonoidHom.one_apply, one_smul] using
      mem_levelSpace.mp hf ⟨_, zpowers_le.mp le_sup_right⟩
  refine ⟨⟨f, hk⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
  have heq : (⟨f, hk⟩ : levelSpace (algFormRep κ e) K) = operator κ e K z ⟨f, hk⟩ := by
    apply Subtype.ext
    exact he.symm
  exact sub_eq_zero.mpr heq

theorem fixed_dimension_eq [IsLevel K] {z : unitary (𝔸f E)} {d : ℕ}
    (hz : scalarFin n z ∈ stdLevel E n)
    (hord : ∀ i : ℕ, scalarFin n z ^ i ∈ K ↔ d ∣ i)
    (hfree : ∀ x, classAut stdRatPoints (K ⊔ zpowers (scalarFin n z)) x = ⊥)
    (hk : ∀ x, classAut stdRatPoints K x = ⊥) :
    d * finrank ℂ (LinearMap.ker
        (difference (V := levelSpace (algFormRep κ e) K) (operator κ e K z))) =
      finrank ℂ (levelSpace (algFormRep κ e) K) := by
  have hJ : IsLevel (K ⊔ zpowers (scalarFin n z)) :=
    ⟨sup_le IsLevel.le (zpowers_le.mpr hz), Subgroup.isOpen_mono le_sup_left IsLevel.isOpen⟩
  rw [← finrank_map_subtype_eq, fixed_eq, ← scalar_index K hord]
  exact index_dimension κ e K le_sup_left hfree hk

end Colmez.RankScalar
