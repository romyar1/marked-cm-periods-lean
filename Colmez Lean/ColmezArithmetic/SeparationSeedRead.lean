import ColmezArithmetic.SeparationSeedTheta

/-!
# Pulling back the integral section in theta coordinates

Only the line frames are compared. In these frames the canonical
pullback reads the doubled function, and the point over the marker
field reads the indicated first division point.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension.Theta
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
  PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} {R : M.Extension} {e : R.k →+* ℂ} {K : H.Chart τ F}
    {j : H.I} (P : R.Theta e K j) (h : R.polarization.ParallelogramLaw)

set_option maxHeartbeats 1200000 in
theorem read :
    (P.X h).read R.sectionPull = K.read H.S ∘ multiplication F 1 := by
  funext z
  obtain ⟨a,ha,hf⟩ := P.compatible z
  let i := K.index (multiplication F 1 z)
  have hin : LandsIn (P.point z) (R.line.opens i) := by
    apply landsIn_preimage.mpr
    rw [P.point_doubled]
    exact K.inside _
  have hv := (thetaEval_eq_iff P.coords ((P.cover h).sections R.sectionPull)
    ((P.X h).read R.sectionPull)).mp rfl a z ha
  rw [← (eq_div_iff ha).mp hv]
  have hg := (P.cover h).lift.2 R.sectionPull a i _ _
    (((P.coords.hasFieldCoords z) a).1.mpr (isUnit_iff_ne_zero.mpr ha)) hin
  change ((P.cover h).sections R.sectionPull).val a (of ℂ) (atGeneric P.U.expMap z) =
    P.u (a,i) (of ℂ) (atGeneric P.U.expMap z) * R.sectionPull.val i (of ℂ) (P.point z) at hg
  rw [hg,R.sectionPull_value,P.point_doubled, mul_comm _ (P.θ z a),← mul_assoc]
  change P.θ z a * P.u (a,i) (of ℂ) (atGeneric P.U.expMap z) *
    H.S.val i (of ℂ) (K.e (multiplication F 1 z)).left = _
  rw [show P.θ z a * P.u (a,i) (of ℂ) (atGeneric P.U.expMap z) = _ from hf]
  rfl

theorem generator (ht : specMap e ≫ R.point = (K.e (firstAddress F)).left) :
    (P.b h).ReadsGenerator one_ne_zero R.z := by
  change P.point (firstAddress F) = 𝟙 _ ≫ specMap e ≫ R.z.left
  rw [Category.id_comp]
  apply R.change.isPullback.hom_ext
  · rw [Category.assoc (specMap e),R.z_projection,ht]
    exact P.uniform _
  · rw [P.point_base,Category.assoc,Over.w]
    exact (Category.comp_id _).symm

def Action [ModuleObj (𝓞 F) R.A] : Prop :=
  ∀ (a : 𝓞 F) (z : TorusSpace F), P.point (diagonal a z) = P.point z ≫ (a • 𝟙 R.A).left

theorem integral [ModuleObj (𝓞 F) R.A] (ha : P.Action) :
    (P.b h).IntegralAction (fun a : 𝓞 F => a • 𝟙 (R.power h).A) := by
  intro a z
  exact (ha a z).trans (Category.assoc _ _ _)

end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension.Theta
