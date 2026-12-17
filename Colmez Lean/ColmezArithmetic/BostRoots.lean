import ColmezArithmetic.BostIsometry

/-!
# Orthogonal cyclotomic columns, repeated once for each root

The geometric sum argument adapts Axiom Math, Apache 2.0, c578e9b1,
`New/Derivatives/Vacuum/TightFrames.lean`, lines 1173–1187.
-/

noncomputable section
namespace Colmez.Vacuum

open New NumberField Finset
open scoped Classical ComplexConjugate

variable {E R : Type} [Field E] [CMType E] {q : ℕ} {ζ : E}

theorem orthogonal_roots (hq : q ≠ 0) (hz : IsPrimitiveRoot ζ q)
    (u v : InfinitePlace E) (h : Φ u ζ = Φ v ζ → u = v) :
    ∑ i : Fin q, conj (Φ u (ζ ^ i.val)) * Φ v (ζ ^ i.val) =
      if u = v then (q : ℂ) else 0 := by
  have hp (w : InfinitePlace E) : IsPrimitiveRoot (Φ w ζ) q := hz.map_of_injective (Φ w).injective
  have hne := (hp u).ne_zero hq
  have hc : conj (Φ u ζ) = (Φ u ζ)⁻¹ := (Complex.inv_eq_conj ((hp u).norm'_eq_one hq)).symm
  simp only [map_pow,hc,← mul_pow,← sum_range]
  split_ifs with he
  · subst v
    simp [hne]
  · have hm : (Φ u ζ)⁻¹ * Φ v ζ ≠ 1 :=
      fun e => he (h ((inv_mul_eq_one₀ hne).mp e))
    rw [geom_sum_eq hm]
    simp [mul_pow,(hp u).pow_eq_one,(hp v).pow_eq_one]

def column (ζ : E) (j : Fin q × Fin q) (i : InfinitePlace E × Unit) :=
  (q : ℂ)⁻¹ * Φ i.1 (ζ ^ j.1.val)

theorem column_tight (hq : q ≠ 0) (hz : IsPrimitiveRoot ζ q) (r : InfinitePlace E → R)
    (h : ∀ u v, r u = r v → Φ u ζ = Φ v ζ → u = v) :
    Tight (Prod.map r (id : Unit → Unit)) (column (q := q) ζ) := by
  rintro ⟨u,⟨⟩⟩ ⟨v,⟨⟩⟩ hr
  have hs := orthogonal_roots hq hz u v (h u v (congrArg Prod.fst hr))
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hm (i : Fin q × Fin q) :
      conj (column ζ i (u,())) * column ζ i (v,()) =
        (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (conj (Φ u (ζ ^ i.1.val)) * Φ v (ζ ^ i.1.val)) := by
    simp only [column,map_mul,map_inv₀,map_natCast]
    ring
  rw [Fintype.sum_prod_type_right]
  simp only [hm,← mul_sum,hs]
  by_cases he : u = v
  · simp [he]
    field_simp
  · simp [he]

end Colmez.Vacuum
