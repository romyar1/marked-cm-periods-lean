import ColmezArithmetic.SeparationRefineTensor

/-!
# Normalized evaluation of a quotient frame on an arbitrary period cover
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat Filter Topology
open scoped Classical
namespace Colmez.Vacuum.Refinement
variable {S : Scheme.{0}} {A : Over S} [AddObj A] {V : Type} [FinComplexSpace V]
    {Λ : Submodule ℤ V} [IsFullRankLattice Λ] {b : Spec (of ℂ) ⟶ S}
    (e : V →+ (Over.mk b ⟶ A)) (ker : ∀ z, e z = 0 ↔ z ∈ Λ)
    (hol : ∀ z, HolomorphicAt (fun w => (e w).left) z)
    {I : Type} (D : LineBundle A.left I)
    (F : AnalyticFrame (fun z => (e z).left) D) {u : I → PointFn A.left}

include ker hol in
theorem frame_compare (hu : D.IsFrame u) (per : F.Transforms Λ (fun _ _ => 1))
    (z w : V) (i j : I)
    (hi : LandsIn (e z).left (D.opens i)) (hj : LandsIn (e w).left (D.opens j)) :
    F.value z i * u i (of ℂ) (e z).left = F.value w j * u j (of ℂ) (e w).left := by
  choose a ha using fun x => D.exists_landsIn (e x).left
  let g (x : V) := F.value x (a x) * u (a x) (of ℂ) (e x).left
  have hg (x : V) (k : I) (hk : LandsIn (e x).left (D.opens k)) :
      g x = F.value x k * u k (of ℂ) (e x).left := by
    rw [hu.1.2 k (a x) _ _ hk (ha x),← mul_assoc,F.transition _ _ _ hk (ha x)]
  have hd : Differentiable ℂ g := by
    intro x
    obtain ⟨h₀,h₁⟩ := hol x (hu.1.1 (a x)) (ha x)
    apply ((F.analytic x (a x) (ha x)).mul h₁).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with y hy
    exact hg y _ hy
  have hb : IsCompact (Set.range g) := by
    refine IsZLattice.isCompact_range_of_periodic Λ g hd.continuous ?_
    intro x l hl
    have he : e (x+l) = e x := by rw [map_add,(ker _).mpr hl,add_zero]
    rw [hg (x+l) (a x) (by rw [he]; exact ha x),per _ hl x _ (ha x),one_mul,he,hg x _ (ha x)]
  rw [← hg _ i hi,← hg _ j hj]
  exact hd.apply_eq_apply_of_bounded hb.isBounded z w

include ker hol in
theorem normalized (hu : D.IsFrame u) (per : F.Transforms Λ (fun _ _ => 1))
    (i : I) (hi : LandsIn (e 0).left (D.opens i)) (z : V)
    (hz : LandsIn (e z).left (D.opens i))
    (a d : V → ℂ) (hv : ∀ x, F.value x i = d x * (a x)⁻¹) (h₀ : d 0 = a 0) :
    u i (of ℂ) (e 0).left * a z = u i (of ℂ) (e z).left * d z := by
  have hn (w : V) (hw : LandsIn (e w).left (D.opens i)) : a w ≠ 0 := by
    have hm := F.nonzero _ _ hw
    rw [hv] at hm
    intro h
    exact hm (by rw [h,inv_zero,mul_zero])
  have h := frame_compare e ker hol D F hu per z 0 i i hz hi
  rw [hv,hv,h₀,mul_inv_cancel₀ (hn _ hi),one_mul] at h
  rw [← h]
  field_simp [hn z hz]

end Colmez.Vacuum.Refinement
