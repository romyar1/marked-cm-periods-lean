import ColmezArithmetic.GoodDistinct

/-!
# Frobenius orbits and fixed points in the residue field
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField Polynomial
open scoped Classical

variable {k Ω : Type} [Field k] [Fintype k] [Field Ω]

/-- A finite subfield is the full set of fixed points of the
Frobenius power corresponding to its cardinality. -/
theorem lift_fixed_point (φ : k →+* Ω) {y : Ω} (hy : y ^ Fintype.card k = y) :
    ∃ x, φ x = y := by
  have hb : 1 < Fintype.card k := Fintype.one_lt_card
  have hs : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,← Finset.card_def,
      Finset.card_univ,natDegree_X_pow_sub_X hb]
  have he := hs.roots_map φ
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,FiniteField.roots_X_pow_card_sub_X] at he
  have hn : (X ^ Fintype.card k - X : Polynomial Ω) ≠ 0 := by
    intro hz
    have hh := natDegree_X_pow_sub_X (R := Ω) hb
    rw [hz,natDegree_zero] at hh
    omega
  have hm : y ∈ (X ^ Fintype.card k - X : Polynomial Ω).roots :=
    (Polynomial.mem_roots hn).mpr (by simp [IsRoot,hy])
  rw [he,Multiset.mem_map] at hm
  obtain ⟨x,_,hx⟩ := hm
  exact ⟨x,hx⟩

/-- Two embeddings into an arbitrary residue field differ by a
Frobenius power in the range of the actual residue degree. -/
theorem finite_field_orbit (p : ℕ) [Fact p.Prime] [CharP Ω p] (φ ψ : k →+* Ω)
    {d : ℕ} (hd : p ^ d = Fintype.card k) :
    ∃ n : Fin d, ∀ x, ψ x = φ x ^ (p ^ n.val) := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (φ.injective (by rw [map_natCast,map_zero,CharP.cast_eq_zero]))
  let := ZMod.algebra k p
  let := ZMod.algebra Ω p
  let := φ.toAlgebra
  have : IsScalarTower (ZMod p) k Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let g : k →ₐ[ZMod p] Ω := ⟨ψ,fun x => DFunLike.congr_fun
    (show ψ.comp (algebraMap (ZMod p) k) = algebraMap (ZMod p) Ω from Subsingleton.elim _ _) x⟩
  let e := Normal.algHomEquivAut (ZMod p) Ω k
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) k).2 (e g)
  have hdim : Module.finrank (ZMod p) k = d :=
    (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective
      ((FiniteField.pow_finrank_eq_card p k).trans hd.symm)
  refine ⟨⟨n.val,n.isLt.trans_eq hdim⟩,fun x => ?_⟩
  have he := congrArg e.symm hn
  rw [Equiv.symm_apply_apply] at he
  change g x = φ x ^ (p ^ n.val)
  rw [← he]
  change φ ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ n.val) x) = _
  rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,map_pow]

end Colmez.Local.Good
