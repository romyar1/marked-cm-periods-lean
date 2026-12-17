import ColmezArithmetic.SeparationSeedFrame

/-!
# A periodic analytic frame kills the kernel character

A frame of the pullback by doubling gives an entire function by
evaluation against the analytic frame at twice the argument. It is
lattice-periodic and hence constant. Its values over the same point
of the double cover then agree in every chart.
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory Filter Topology
open scoped Classical
namespace Colmez.Vacuum.Refinement
variable {A : Over (Spec (of ℂ))} [IsAbelianScheme A] {I : Type} (D : LineBundle A.left I)
    {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V} [IsFullRankLattice Λ]
    (e : V →+ ComplexPoint A) (ker : ∀ z, e z = 0 ↔ z ∈ Λ)
    (onto : Function.Surjective e) (hol : ∀ z, HolomorphicAt (fun w => (e w).left) z)
    (F : AnalyticFrame (fun z => (e z).left) D)
    (per : ∀ (z w : V) (i : I), e z = e w → LandsIn (e z).left (D.opens i) →
      F.value z i = F.value w i)

include ker onto hol per in
set_option maxHeartbeats 1450000 in
theorem double_invariant {u : I → PointFn A.left}
    (hu : (D.pull ((2 : ℕ) • 𝟙 A).left).IsFrame u)
    (i : I) (v w : ComplexPoint A) (eq : v ≫ ((2 : ℕ) • 𝟙 A) = w ≫ ((2 : ℕ) • 𝟙 A))
    (hi : LandsIn (v ≫ ((2 : ℕ) • 𝟙 A)).left (D.opens i)) :
    u i (of ℂ) v.left = u i (of ℂ) w.left := by
  let f := (2 : ℕ) • 𝟙 A
  have hmap (z : V) : e z ≫ f = e (z + z) := by
    simp only [f,comp_add,Category.comp_id,two_smul,map_add]
  have hin (z : V) (j : I) :
      LandsIn (e z).left ((D.pull f.left).opens j) ↔ LandsIn (e (z + z)).left (D.opens j) := by
    rw [← hmap]
    exact landsIn_preimage
  choose a ha using fun z : V => D.exists_landsIn (e (z + z)).left
  let g (z : V) := F.value (z + z) (a z) * u (a z) (of ℂ) (e z).left
  have hg (z : V) (j : I) (hj : LandsIn (e (z + z)).left (D.opens j)) :
      g z = F.value (z + z) j * u j (of ℂ) (e z).left := by
    have ht := hu.1.2 j (a z) _ _ ((hin z j).mpr hj) ((hin z (a z)).mpr (ha z))
    change u j (of ℂ) (e z).left =
      D.transition j (a z) (of ℂ) (e z ≫ f).left * u (a z) (of ℂ) (e z).left at ht
    rw [hmap] at ht
    rw [ht,← mul_assoc,F.transition _ _ _ hj (ha z)]
  have hd : Differentiable ℂ g := by
    intro z
    obtain ⟨h₀,h₁⟩ := hol z (hu.1.1 (a z)) ((hin z _).mpr (ha z))
    have h₂ := (F.analytic _ _ (ha z)).comp (f := fun t : V => t + t)
      (analyticAt_id.add analyticAt_id)
    apply (h₂.mul h₁).differentiableAt.congr_of_eventuallyEq
    filter_upwards [h₀] with y hy
    exact hg y _ ((hin y _).mp hy)
  have same (x y : V) (he : e x = e y) : g x = g y := by
    have hxy : e (x + x) = e (y + y) := by rw [map_add,map_add,he]
    have hy := ha x
    rw [hxy] at hy
    rw [hg x _ (ha x),hg y _ hy,per _ _ _ hxy (ha x),he]
  have hcompact : IsCompact (Set.range g) := by
    refine IsZLattice.isCompact_range_of_periodic Λ g hd.continuous fun z l hl => same _ _ ?_
    rw [map_add,(ker _).mpr hl,add_zero]
  obtain ⟨x,rfl⟩ := onto v
  obtain ⟨y,rfl⟩ := onto w
  change e x ≫ f = e y ≫ f at eq
  change LandsIn (e x ≫ f).left (D.opens i) at hi
  rw [hmap,hmap] at eq
  rw [hmap] at hi
  have he := hd.apply_eq_apply_of_bounded hcompact.isBounded x y
  have hy := hi
  rw [eq] at hy
  rw [hg x i hi,hg y i hy,← per _ _ i eq hi] at he
  exact mul_left_cancel₀ (F.nonzero _ _ hi) he

end Colmez.Vacuum.Refinement
