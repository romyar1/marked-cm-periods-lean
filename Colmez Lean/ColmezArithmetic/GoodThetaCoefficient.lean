import ColmezArithmetic.GoodThetaRatio

/-!
# The normalized analytic scalar in the translation frame

The periodicity and Liouville argument follows Axiom Math, c578e9b1,
Apache 2.0, `New/Derivatives/Vacuum/FibreWeilPairing.lean`.
Here the line has arbitrary local trivializations, and the covering map
is only required to be holomorphic and periodic.
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety Colmez.Vacuum CategoryTheory AlgebraicGeometry CommRingCat Complex Filter Topology
open scoped Classical

variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I : Type}
    {L : LineBundle X I} {t : V → (Spec (of ℂ) ⟶ X)}
    (F : AnalyticFrame t L) {a : V} {f : X ⟶ X}
    (hf : ∀ z, t (z+a) = t z ≫ f) {w : I × I → PointFn X}
    (hw : (L.mul (L.pull f).inv).IsFrame w)
    (hol : ∀ z, HolomorphicAt t z)

variable {Λ : Submodule ℤ V} [IsFullRankLattice Λ] {B : RealComplexForm V} {χ : V → ℂ}
    (hper : ∀ l ∈ Λ, ∀ z, t (z+l) = t z) (hB : IsAppellHumbert (L := Λ) B χ)
    (ha : F.Multiplier Λ B χ)

include hf hw hol hper hB ha in
theorem coefficient :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z i j, LandsIn (t z) (L.opens i) → LandsIn (t (z+a)) (L.opens j) →
      F.value z i * w (i,j) (of ℂ) (t z) =
        c * exp (-(B a z + B a a / 2)) * F.value (z+a) j := by
  obtain ⟨g,hg,hn,he⟩ := exists_ratio F hf hw hol
  have period (l : V) (hl : l ∈ Λ) (z : V) :
      g (z+l) * exp (B l a) = g z := by
    obtain ⟨i,hi⟩ := L.exists_landsIn (t z)
    obtain ⟨j,hj⟩ := L.exists_landsIn (t (z+a))
    have perm : z + l + a = z + a + l := add_right_comm ..
    have per (v : V) : t (v+l) = t v := hper l hl v
    have q := he (z+l) i j ((per z).symm ▸ hi) (perm.symm ▸ (per (z+a)).symm ▸ hj)
    rw [perm,ha l hl (z+a) j hj,ha l hl z i hi,per z] at q
    rw [show B l (z+a) + B l l / 2 = (B l z + B l l / 2) + B l a by rw [map_add]; ring,exp_add] at q
    have hχ : χ l ≠ 0 := norm_ne_zero_iff.mp (by rw [hB.norm_eq_one l hl]; exact one_ne_zero)
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hχ (exp_ne_zero (B l z + B l l / 2)))
      (F.nonzero _ _ hj))
    linear_combination q - (χ l * exp (B l z + B l l / 2)) * he z i j hi hj
  let r (z : V) := g z * exp (B a z)
  have hr : Differentiable ℂ r := fun z =>
    (hg z).mul ((B a).analyticAt z).cexp.differentiableAt
  have compact : IsCompact (Set.range fun z => ‖r z‖) := by
    refine IsZLattice.isCompact_range_of_periodic Λ _ hr.continuous.norm fun z l hl => ?_
    have p := congrArg norm (period l hl z)
    simp only [norm_mul,norm_exp] at p
    simp only [r,map_add,exp_add,norm_mul,norm_exp]
    rw [hB.re_symm a l]
    linear_combination Real.exp (B a z).re * p
  obtain ⟨C,hC⟩ := compact.bddAbove
  have const (z : V) := hr.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C,Set.forall_mem_range.mpr fun v => hC ⟨v,rfl⟩⟩) z 0
  refine ⟨g 0 * exp (B a a / 2),mul_ne_zero (hn _) (exp_ne_zero _),fun z i j hi hj => ?_⟩
  have hz := const z
  simp only [r,map_zero,exp_zero,mul_one] at hz
  rw [← he z i j hi hj,← hz, mul_assoc (g z),mul_assoc (g z),← exp_add,← exp_add,
    add_neg_cancel,exp_zero,mul_one]


end Colmez.Local.ThetaLift
