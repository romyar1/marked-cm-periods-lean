import ColmezArithmetic.SeparationTripleConstant

/-!
# Recovering the complex period law from a metric

A local analytic frame with a prescribed Gaussian norm gives an entire
quotient for each period. Its absolute value is constant, so the only
undetermined scalar is its value at zero. No semicharacter is needed.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat Filter Topology
open scoped Classical
namespace Colmez.Vacuum.AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I} (F : AnalyticFrame p L)
    {Λ : Submodule ℤ V} {B : RealComplexForm V}

def Metric (Λ : Submodule ℤ V) (B : RealComplexForm V) : Prop :=
  ∀ l ∈ Λ, ∀ z i, LandsIn (p z) (L.opens i) →
    ‖F.value (z+l) i‖ = ‖Complex.exp (B l z + B l l / 2)‖ * ‖F.value z i‖

omit [FinComplexSpace V] in
private theorem bounded_of_norm {f : V → ℂ} (h : IsCompact (Set.range fun z => ‖f z‖)) :
    Bornology.IsBounded (Set.range f) := by
  obtain ⟨c,hc⟩ := h.bddAbove
  refine isBounded_iff_forall_norm_le.mpr ⟨c,?_⟩
  rintro _ ⟨z,rfl⟩
  exact hc ⟨z,rfl⟩

set_option maxHeartbeats 800000 in
theorem shift_of_metric (hol : ∀ x, HolomorphicAt p x) (h : F.Metric Λ B)
    {l : V} (hl : l ∈ Λ) (per : ∀ z, p (z+l) = p z)
    (z : V) (i j : I) (hi : LandsIn (p z) (L.opens i)) (hj : LandsIn (p 0) (L.opens j)) :
    F.value (z+l) i * F.value 0 j =
      Complex.exp (B l z) * F.value l j * F.value z i := by
  choose a ha using fun x => L.exists_landsIn (p x)
  let q (x : V) := F.value (x+l) (a x) / (Complex.exp (B l x) * F.value x (a x))
  have hp (x : V) (k : I) (hk : LandsIn (p x) (L.opens k)) :
      LandsIn (p (x+l)) (L.opens k) := by rwa [per]
  have hq (x : V) (k : I) (hk : LandsIn (p x) (L.opens k)) :
      q x = F.value (x+l) k / (Complex.exp (B l x) * F.value x k) := by
    have ht := F.transition _ _ _ (hp x k hk) (hp x _ (ha x))
    rw [per] at ht
    unfold q
    rw [← ht,← F.transition _ k _ hk (ha x),← mul_assoc]
    exact mul_div_mul_right _ _ (L.isUnit_transition hk (ha x)).ne_zero
  have hd : Differentiable ℂ q := by
    intro x
    have h₀ := (hol x (PointFn.isRegularOn_ofSection 0) (ha x)).1
    have h₁ := (F.analytic _ _ (hp x _ (ha x))).differentiableAt.comp x
      (differentiableAt_id.add_const l)
    have h₂ := ((B l).differentiableAt.cexp).mul (F.analytic _ _ (ha x)).differentiableAt
    have h₃ : (fun y => Complex.exp (B l y) * F.value y (a x)) x ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (F.nonzero _ _ (ha x))
    apply (h₁.mul (h₂.inv h₃)).congr_of_eventuallyEq
    filter_upwards [h₀] with y hy
    exact (hq _ _ hy).trans (div_eq_mul_inv _ _)
  have hb : IsCompact (Set.range fun x => ‖q x‖) := by
    have hval (x : V) : ‖q x‖ = ‖Complex.exp (B l l / 2)‖ := by
      unfold q
      rw [norm_div,h _ hl _ _ (ha x),Complex.exp_add,norm_mul,norm_mul]
      have hx := norm_ne_zero_iff.mpr (F.nonzero _ _ (ha x))
      have he := norm_ne_zero_iff.mpr (Complex.exp_ne_zero (B l x))
      field_simp
    simp only [hval,Set.range_const]
    exact isCompact_singleton
  have he := hd.apply_eq_apply_of_bounded (bounded_of_norm hb) z 0
  rw [hq z i hi,hq 0 j hj,zero_add,map_zero,Complex.exp_zero,one_mul,
    div_eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) (F.nonzero _ _ hi)) (F.nonzero _ _ hj)] at he
  exact he.trans (by ring)

variable [IsFullRankLattice Λ]

set_option maxHeartbeats 800000 in
theorem trivial_periods (hol : ∀ x, HolomorphicAt p x) (per : ∀ l ∈ Λ, ∀ z, p (z+l) = p z)
    {u : I → PointFn X} (hu : L.IsFrame u)
    (hn : ∀ l ∈ Λ, ∀ z i, LandsIn (p z) (L.opens i) → ‖F.value (z+l) i‖ = ‖F.value z i‖) :
    F.Transforms Λ (fun _ _ => 1) := by
  choose a ha using fun x => L.exists_landsIn (p x)
  let g (x : V) := F.value x (a x) * u (a x) (of ℂ) (p x)
  have hg (x : V) (k : I) (hk : LandsIn (p x) (L.opens k)) :
      g x = F.value x k * u k (of ℂ) (p x) := by
    rw [hu.1.2 k (a x) _ _ hk (ha x),← mul_assoc,F.transition _ _ _ hk (ha x)]
  have hd : Differentiable ℂ g := by
    intro x
    obtain ⟨h₀,h₁⟩ := hol x (hu.1.1 (a x)) (ha x)
    apply ((F.analytic x (a x) (ha x)).mul h₁).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with y hy
    exact hg y _ hy
  have hb : IsCompact (Set.range fun x => ‖g x‖) := by
    refine IsZLattice.isCompact_range_of_periodic Λ _ hd.continuous.norm ?_
    intro x l hl
    rw [hg (x+l) (a x) (by rw [per _ hl]; exact ha x),per _ hl,hg x _ (ha x),norm_mul,
      norm_mul,hn _ hl x _ (ha x)]
  intro l hl x i hi
  have eq := hd.apply_eq_apply_of_bounded (bounded_of_norm hb) (x+l) x
  rw [hg (x+l) i (by rw [per _ hl]; exact hi),per _ hl,hg x i hi] at eq
  rw [one_mul]
  exact mul_right_cancel₀ (hu.2 _ _ _ hi).ne_zero eq

end Colmez.Vacuum.AnalyticFrame
