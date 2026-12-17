import ColmezArithmetic.GaussContent
import ColmezArithmetic.Conductor
import ColmezArithmetic.Projection

/-!
# The product over a fiber of the restriction of embeddings

Apply the orbit polynomial to a polynomial whose coefficients are an
integral basis. Its content records the entire difference ideal. This
avoids choosing a uniformizer that realizes several minima simultaneously.
-/
noncomputable section
open Finset Polynomial SharedLean.CM
open scoped Classical
namespace Colmez
variable {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R]

def fixedDifference (g : G) (H : Subgroup G) (R : Type*) [CommRing R]
    [MulSemiringAction G R] : Ideal R :=
  Ideal.span {x | ∃ a : R, (∀ h : H, h.val • a = a) ∧ g • a - a = x}

private abbrev act (g : G) : R →+* R := MulSemiringAction.toRingHom G R g

private theorem act_mul_map (f : R[X]) (g h : G) :
    (f.map (act h)).map (act g) = f.map (act (g * h)) := by
  ext i
  simp only [coeff_map]
  exact (mul_smul g h (f.coeff i)).symm

private theorem orbit_invariant (H : Subgroup G) [Fintype H] (f : R[X]) (s : H) :
    (∏ h : H, (C (f.map (act h.val)) - X : R[X][X])).map (mapRingHom (act s.val)) =
      ∏ h : H, (C (f.map (act h.val)) - X : R[X][X]) := by
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft s) _ _ fun h => ?_
  rw [Polynomial.map_sub, map_C, map_X]
  exact congrArg (fun z : R[X] => C z - X) (act_mul_map f s.val h.val)

private theorem orbit_vanish (H : Subgroup G) [Fintype H] (f : R[X]) (g : G) :
    (∏ h : H, (f.map (act (g * h.val)) - f)).map
      (Ideal.Quotient.mk (fixedDifference g H R)) = 0 := by
  let q := Ideal.Quotient.mk (fixedDifference g H R)
  let p : R[X][X] := ∏ h : H, (C (f.map (act h.val)) - X)
  have hfix (i j : ℕ) (s : H) : s.val • ((p.coeff i).coeff j) = (p.coeff i).coeff j := by
    have e : p.map (mapRingHom (act s.val)) = p := orbit_invariant H f s
    have e' := congrArg (fun r : R[X][X] => (r.coeff i).coeff j) e
    change ((p.map (mapRingHom (act s.val))).coeff i).coeff j = (p.coeff i).coeff j at e'
    rw [coeff_map] at e'
    exact (coeff_map (p := p.coeff i) (act s.val) j).symm.trans e'
  have eq : p.map (mapRingHom (q.comp (act g))) = p.map (mapRingHom q) := by
    ext i j
    rw [coeff_map, coeff_map]
    change ((p.coeff i).map (q.comp (act g))).coeff j = ((p.coeff i).map q).coeff j
    rw [coeff_map, coeff_map]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨_, hfix i j, rfl⟩)
  have val := congrArg (eval (f.map q)) eq
  dsimp only [p] at val
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_C, map_X, eval_prod, eval_sub,
    eval_C, eval_X] at val
  have hz : (∏ h : H, (mapRingHom q (f.map (act h.val)) - f.map q)) = 0 := by
    apply prod_eq_zero (mem_univ (1 : H))
    apply sub_eq_zero.mpr
    change (f.map (act (1 : G))).map q = _
    congr 1
    ext n
    rw [coeff_map]
    exact one_smul G _
  rw [hz] at val
  rw [Polynomial.map_prod]
  refine Eq.trans (prod_congr rfl ?_) val
  intro h _
  rw [Polynomial.map_sub, ← act_mul_map f g h.val]
  exact congrArg (fun z => z - f.map q) (Polynomial.map_map (act g) q (f.map (act h.val)))

private theorem content_diff {n : ℕ} (b : Module.Basis (Fin n) ℤ R) (f : R[X])
    (hf : ∀ i : Fin n, f.coeff i.val = b i) (g : G) :
    (f.map (act g) - f).contentIdeal = conjugateDifference g R := by
  apply le_antisymm
  · rw [contentIdeal_def, Ideal.span_le]
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hx
    rw [coeff_sub, coeff_map]
    exact Ideal.subset_span ⟨f.coeff i, rfl⟩
  · rw [conjugateDifference, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    change act g x - x ∈ (f.map (act g) - f).contentIdeal
    have e (i : Fin n) : act g (b i) - b i ∈ (f.map (act g) - f).contentIdeal := by
      have h := (f.map (act g) - f).coeff_mem_contentIdeal i.val
      rwa [coeff_sub, coeff_map, hf] at h
    rw [← b.sum_repr x, map_sum, ← sum_sub_distrib]
    simp only [map_zsmul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_sub, zsmul_eq_mul]
    exact Ideal.mul_mem_left _ _ (e i)

/-- One inclusion of the ramification identity. It holds for every
subgroup and every integral basis, before any completion. -/
theorem prod_difference_le_fixed [IsDedekindDomain R] [Module.Finite ℤ R] [Module.Free ℤ R]
    (H : Subgroup G) [Fintype H] (g : G) :
    (∏ h : H, conjugateDifference (g * h.val) R) ≤ fixedDifference g H R := by
  let b := Module.finBasis ℤ R
  let f : R[X] := ∑ i, monomial i.val (b i)
  have hf (i : Fin (Module.finrank ℤ R)) : f.coeff i.val = b i := by
    simp [f, coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  simp_rw [← content_diff b f hf]
  rw [← content_prod]
  have h := orbit_vanish H f g
  rw [← contentIdeal_eq_bot_iff, contentIdeal_map_eq_map_contentIdeal,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h
  exact h



open New.Colmez
variable [IsDedekindDomain R] [FaithfulSMul G R] [Fintype G]

/-- For an element fixed by H, subtract its translate as a constant
vector. The result vanishes at every coordinate of the coset gH. -/
theorem fixed_le_prod_difference (H : Subgroup G) [Fintype H] {g : G} (hg : g ∉ H)
    (hm : FullProduct (MulSemiringAction.toRingHom G R) 1) :
    fixedDifference g H R ≤ ∏ h : H, conjugateDifference (g * h.val) R := by
  rw [fixedDifference, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  let f : H → G := fun h => g * h.val
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (mul_left_cancel h)
  have h1 : 1 ∉ univ.image f := by
    intro he
    obtain ⟨i, _, hi⟩ := mem_image.mp he
    exact hg (by rw [eq_inv_of_mul_eq_one_left (show g * i.val = 1 from hi)]
                 exact H.inv_mem i.property)
  have hprod := subset_projection _ actionFamily_injective _ hm _ h1
  rw [prod_image hinj.injOn] at hprod
  simp only [actionFamily_difference] at hprod
  refine hprod.le ?_
  let τ := MulSemiringAction.toRingHom G R
  refine ⟨(g • a) • (1 : G → R) - conjVec τ a,
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_typeLattice τ))
      (conjVec_mem_typeLattice τ a), ?_, ?_⟩
  · change (g • a) * 1 - (1 : G) • a = _
    rw [mul_one, one_smul]
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    change (g • a) * 1 - (g * i.val) • a = 0
    rw [mul_one, mul_smul, ha i, sub_self]

/-- Equality in the splitting field for any nontrivial restriction.
H is the stabilizer of the marked embedding. -/
theorem fixedDifference_eq_prod [Module.Finite ℤ R] [Module.Free ℤ R]
    (H : Subgroup G) [Fintype H] {g : G} (hg : g ∉ H)
    (hm : FullProduct (MulSemiringAction.toRingHom G R) 1) :
    fixedDifference g H R = ∏ h : H, conjugateDifference (g * h.val) R :=
  le_antisymm (fixed_le_prod_difference H hg hm) (prod_difference_le_fixed H g)

end Colmez
