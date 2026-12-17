import ColmezArithmetic.GoodReadingRestriction

/-!
# Taylor comparison from the coordinate tangents of a complex uniformization
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  TrivSqZeroExt SeriesPoint
open scoped Classical

variable {I P : Type} [Fintype I] [Fintype P]
    {S : Scheme.{0}} {s : Spec (of ℂ) ⟶ S} {A : Over S} [IsAbelianScheme A] {d : ℕ}
    (e : (P → ℂ) →+ (Over.mk s ⟶ A)) (E : (I → ℂ) →ₗ[ℂ] (P → ℂ))
    (q : Spec (of (MvPowerSeries I ℂ)) ⟶ A.left) {W : A.left.Opens}

private theorem read_map {R T : Type} [CommRing R] [CommRing T] {X : Scheme.{0}}
    {V : X.Opens} {y : Spec (of R) ⟶ X} {g : PointFn X} (hr : g.IsRegularOn V)
    (hy : LandsIn y V) (φ : R →+* T) :
    g _ (specMap φ ≫ y) = φ (g _ y) := hr (ofHom φ) y hy

private theorem jet_sum (F : MvPowerSeries I ℂ) (v : I → ℂ) :
    (SeriesPoint.jet (RingHom.id ℂ) v F).snd =
      ∑ i, v i * (SeriesPoint.jet (RingHom.id ℂ) (Pi.single i 1) F).snd := by
  simp [jet_apply,Pi.single_apply,mul_comm]

private theorem first_of_basis
    (he : HolomorphicAt (fun w => (e w).left) 0)
    (h₀ : LandsIn (e 0).left W) (hq : LandsIn q W)
    (hjet : ∀ i, IsJet (fun w => (e w).left) 0 (LinearMap.applyₗ (E (Pi.single i 1)))
      (specMap (SeriesPoint.jet (RingHom.id ℂ) (Pi.single i 1)) ≫ q))
    (v : I → ℂ) (f : Γ(A.left,W)) :
    let g := PointFn.ofSection f
    PowerSeries.coeff 1 (g _ (specMap (rayMap v) ≫ q)) =
      deriv (fun z : ℂ => g _ (e (z • E v)).left) 0 := by
  let g := PointFn.ofSection f
  let G (w : P → ℂ) := g (of ℂ) (e w).left
  have hr : g.IsRegularOn W := PointFn.isRegularOn_ofSection f
  have hg : DifferentiableAt ℂ G (0 + (0 : ℂ) • E v) := by
    rw [zero_smul,add_zero]
    exact (he hr h₀).2.differentiableAt
  have hd : deriv (fun z : ℂ => G (z • E v)) 0 = fderiv ℂ G 0 (E v) := by
    simpa only [zero_add,zero_smul] using! hg.deriv_comp_add_smul
  change PowerSeries.coeff 1 (g _ (specMap (rayMap v) ≫ q)) = deriv (fun z : ℂ => G (z • E v)) 0
  rw [read_map hr hq,rayMap_first,jet_sum,hd]
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrArg TrivSqZeroExt.snd (hjet i W f h₀).2
  rw [read_map (PointFn.isRegularOn_ofSection f) hq,
    snd_add,snd_inl,snd_inr,zero_add] at hi
  change (SeriesPoint.jet (RingHom.id ℂ) (Pi.single i 1) (g _ q)).snd =
    fderiv ℂ G 0 (E (Pi.single i 1)) at hi
  rw [hi,← smul_eq_mul,← map_smul,← map_smul]
  have hm : v i • Pi.single i (1 : ℂ) = Pi.single i (v i) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hm]

private theorem spec_comp {R T U : Type} [CommRing R] [CommRing T] [CommRing U]
    (f : R →+* T) (g : T →+* U) :
    specMap g ≫ specMap f = specMap (g.comp f) :=
  (Spec.map_comp (ofHom f) (ofHom g)).symm

theorem taylor_of_basis
    (hd : SmoothOfRelativeDimension d A.hom)
    (he : HolomorphicAt (fun w => (e w).left) 0)
    (hbase : q ≫ A.hom = specMap C ≫ s)
    (hdouble : specMap (rescale (fun _ => (2 : ℂ))) ≫ q = q ≫ (2 • 𝟙 A).left)
    (hW : IsAffineOpen W) (h₀ : LandsIn (e 0).left W) (hq : LandsIn q W)
    (hcenter : specMap constantCoeff ≫ q = (e 0).left)
    (hjet : ∀ i, IsJet (fun w => (e w).left) 0 (LinearMap.applyₗ (E (Pi.single i 1)))
      (specMap (SeriesPoint.jet (RingHom.id ℂ) (Pi.single i 1)) ≫ q))
    (v : I → ℂ) :
    IsTaylorArc (fun z : ℂ => (e (z • E v)).left) (specMap (rayMap v) ≫ q) := by
  refine taylor_of_double s hd ?_ (fun _ => Over.w _) ?_ ?_ ?_ hW ?_ (hq.comp _) ?_
  · have hp : HolomorphicAt (fun w => (e w).left) ((0 : ℂ) • E v) := by simpa using he
    exact hp.comp (g := fun z : ℂ => z • E v) (analyticAt_id.smul analyticAt_const)
  · intro z
    change (e ((2*z) • E v)).left = (e (z • E v) ≫ (2 • 𝟙 A)).left
    rw [two_mul,add_smul,map_add,AddMonObj.comp_nsmul,Category.comp_id,two_nsmul]
  · rw [Category.assoc,hbase,← Category.assoc,spec_comp,
      show (rayMap v).comp C = PowerSeries.C from RingHom.ext (rayMap_C v)]
  · rw [← Category.assoc,spec_comp,rayMap_rescale,← spec_comp,Category.assoc,hdouble,Category.assoc]
  · simpa using h₀
  intro f
  refine ⟨?_,first_of_basis e E q he h₀ hq hjet v f⟩
  have hr := PointFn.isRegularOn_ofSection f
  rw [read_map hr hq,rayMap_zero,zero_smul,← hcenter,read_map hr hq]

end Colmez.Local.FrameReading
