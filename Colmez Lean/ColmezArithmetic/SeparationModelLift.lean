import ColmezArithmetic.SeparationExpansionLine

/-!
# Conjugating a section lift by a fixed line isomorphism

A commuting square on schemes and an actual line identification
define the lift on the upper line. The resulting section equality
is exact, including the central scalar.
-/
noncomputable section
open New New.Variety New.LineBundle NumberField CategoryTheory AlgebraicGeometry CommRingCat PointFn
open scoped Classical
namespace Colmez.Vacuum.Line
variable {R S : Type} [CommRing R] [CommRing S]
    {X : Over (Spec (of R))} {Y : Over (Spec (of S))} {I J : Type}
    {L : LineBundle X.left I} {M : LineBundle Y.left J}
    {π : Y.left ⟶ X.left} {f : X.left ⟶ X.left} {g : Y ⟶ Y}
    {T : L.H0 R → L.H0 R} {U : L.H0 R → M.H0 S}

set_option maxHeartbeats 1500000 in
theorem conjugate (h : g.left ≫ π = π ≫ f)
    (hU : IsSectionLift M L π U) (hT : IsSectionLift L L f T) :
    ∃ G : Module.End S (M.H0 S), IsSectionLift M M g.left G ∧ ∀ q, U (T q) = G (U q) := by
  obtain ⟨u,hu,hu'⟩ := hU
  obtain ⟨v,hv,hv'⟩ := hT
  have h₁ := pull hv π
  rw [← LineBundle.pull_comp,← h,LineBundle.pull_comp] at h₁
  obtain ⟨a,ha,ha'⟩ := compose hu h₁
  obtain ⟨w,hw,hw'⟩ := compose ha (inverse (pull hu g.left))
  obtain ⟨G,hG,hG'⟩ := exists_isPullbackVia g w hw
  refine ⟨G,⟨w,hG,hG'⟩,fun q => H0_ext fun {i} hi hi' => ?_⟩
  let Q := (L.pull π).mul (((L.pull π).pull g.left).mul (M.pull g.left))
  refine hi.ext_of_dominant (𝟙 _) hi' Q ?_
  rintro ⟨j,l,k⟩ B t ht ht'
  rw [Category.comp_id] at ht ⊢
  obtain ⟨hj,hrest⟩ := landsIn_inf.mp ht'
  obtain ⟨hl,hk⟩ := landsIn_inf.mp hrest
  have hj' := landsIn_preimage.mp hj
  have hl' := landsIn_preimage.mp (landsIn_preimage.mp hl)
  have hk' := landsIn_preimage.mp hk
  have hlf : LandsIn ((t ≫ π) ≫ f) (L.opens l) := by
    rw [Category.assoc,← h,← Category.assoc]
    exact hl'
  have hunit := hu.2 (k,l) B (t ≫ g.left) (landsIn_inf.mpr ⟨hk',landsIn_preimage.mpr hl'⟩)
  rw [hu' (T q) i j B t ht hj',hv' q j l B (t ≫ π) hj' hlf,
    hG' (U q) i k B t ht hk',hu' q k l B (t ≫ g.left) hk' hl',
    hw' i l k B t ht hl hk,ha' i j l B t ht hj hl]
  change _ = (u (i,j) B t * v (j,l) B (t ≫ π) *
    Ring.inverse (u (k,l) B (t ≫ g.left))) * (u (k,l) B (t ≫ g.left) * _)
  rw [mul_assoc (u (i,j) B t * _),← mul_assoc (Ring.inverse _),
    Ring.inverse_mul_cancel _ hunit,one_mul,Category.assoc t g.left,h,← Category.assoc t π,
    mul_assoc]

end Colmez.Vacuum.Line
