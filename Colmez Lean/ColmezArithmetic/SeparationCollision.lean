import ColmezArithmetic.SeparationMarks

/-!
# The Frobenius obstruction for actual long marks

The statement allows any embedding of the common CM overfield into
the complex numbers, and any two embeddings realizing the marks in
that overfield. The Frobenius lift can be modified by inertia and
conjugated by an arbitrary Galois element.
-/

noncomputable section
open New NumberField Filter SharedLean.CM
open scoped Classical
namespace Colmez
open Scales

theorem Scales.eventually_large_dyadic :
    ∀ᶠ x : ℕ in atTop, 2 ≤ ⌈Real.logb 2 (W x ^ 4)⌉₊ := by
  filter_upwards [tendsto_W.eventually (eventually_ge_atTop 2)] with x h
  have hpow : (2 : ℝ) ^ 4 ≤ (D x : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) h 4).trans (D_bounds x).1
  have hh : 2 ^ 4 ≤ D x := by exact_mod_cast hpow
  exact (show 2 ≤ 4 by decide).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)

namespace RefinedBottom
variable {K F E H : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
  [Algebra F E] [Field H] [NumberField H] [IsCMField H]
  {d : BottomData K F} (b : RefinedBottom d) {x p : ℕ}

omit [CMType E] [Algebra F E] in
/-- The full coordinate has order QD for every admissible scale. -/
theorem coordinate_root {ζ : E} (hz : IsPrimitiveRoot ζ (q b.Q x))
    (hcount : D x * A x = T x) : IsPrimitiveRoot (ζ ^ A x) (b.Q * D x) := by
  apply hz.pow (q_pos b.Q_pos x)
  rw [q, ← hcount]
  ac_rfl

/-- The exceptional residue class is forced by a collision on either
the full embeddings or their common QD coordinate. -/
theorem collision {ζ : E} (hz : IsPrimitiveRoot ζ (q b.Q x))
    (hcount : D x * A x = T x) (hk : 2 ≤ ⌈Real.logb 2 (W x ^ 4)⌉₊)
    (w : InfinitePlace E) (u u' : MarkPlaces F w (ζ ^ A x))
    (ψ : H →+* ℂ) (τ τ' : E →+* H) (hu : ψ.comp τ = Φ u.val) (hu' : ψ.comp τ' = Φ u'.val)
    (hp : p.Prime) (hg : ¬ p ∣ b.Q) (P : PrimeLift H p)
    (s : H ≃ₐ[ℚ] H) (i : P.ideal.inertia (H ≃ₐ[ℚ] H)) (h : ℕ)
    (he : (conjugation H).val ((s * (P.frob ^ h * i.val) * s⁻¹) (τ (ζ ^ A x))) =
      τ' (ζ ^ A x)) :
    b.Q * D x ∣ p ^ h + 1 ∧ Odd h ∧ D x ∣ p + 1 := by
  have hn : ¬ p ∣ b.Q * D x := by
    intro hd
    rcases hp.dvd_mul.mp hd with hq | hD
    · exact hg hq
    · exact hg ((hp.dvd_of_dvd_pow hD).trans b.two_dvd)
  have hl : τ' (ζ ^ A x) = τ (ζ ^ A x) := by
    apply ψ.injective
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hu, hu', u'.property.2, u.property.2]
  exact P.long_exit b.Q_pos hk hn (b.coordinate_root hz hcount) τ τ' s i hl he

end RefinedBottom
end Colmez
