import ColmezArithmetic.SeparationSeedBase

/-!
# Theta charts on the actual complex fibre

Use the complex fibre itself as the valuative arc. An analytic
frame in the pulled back line gives a reading for every section.
The lattice of the uniformisation is determined by its projection
to the original Hodge chart.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
  PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian
lemma integerChange {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [AddObj A] [AddObj A']
    {b : S' ⟶ S} {p : (Over.map b).obj A' ⟶ A} [ModuleObj ℤ A] [ModuleObj ℤ A']
    (h : IsGroupBaseChange (R := ℤ) b p) :
    letI : ModuleObj ℤ A := New.instModuleObjInt
    letI : ModuleObj ℤ A' := New.instModuleObjInt
    IsGroupBaseChange (R := ℤ) b p := by
  have ha (T : Over S') (x y : T ⟶ A') :
      (Over.map b).map (x + y) ≫ p = (Over.map b).map x ≫ p + (Over.map b).map y ≫ p :=
    h.pointEquiv.map_add x y
  have hp := h.isPullback
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj ℤ A' := New.instModuleObjInt
  refine ⟨hp,?_⟩
  intro T
  let q : (T ⟶ A') →+ ((Over.map b).obj T ⟶ A) :=
    AddMonoidHom.mk' (fun x => (Over.map b).map x ≫ p) (ha T)
  exact ⟨q.map_add,fun m x => map_zsmul q m x⟩

variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} (R : M.Extension) (e : R.k →+* ℂ) (K : H.Chart τ F)

abbrev complexFibre := (Over.pullback (specMap e)).obj R.A
abbrev π : (Over.map (specMap e)).obj (R.complexFibre e) ⟶ R.A :=
  (Over.mapPullbackAdj (specMap e)).counit R.A
abbrev complexChange := isGroupBaseChange_counit (O := ℤ) (A := R.A) (specMap e)

structure Theta (j : H.I) where
  U : Uniformisation (R.complexFibre e) (TorusSpace F)
  uniform : ∀ z, (atGeneric U.expMap z ≫ (R.π e).left) ≫ R.p.left = (K.e z).left
  I : Type
  bundle : LineBundle (R.complexFibre e).left I
  χ : TorusSpace F → ℂ
  θ : TorusSpace F → I → ℂ
  coords : HasThetaCoords U.lattice (atGeneric U.expMap) bundle
    (pullForm (multiplication F 1) (fockForm _)) χ θ
  u : I × H.I → PointFn (R.complexFibre e).left
  frame : (bundle.mul (R.line.pull (R.π e).left).inv).IsFrame u
  i : I
  nonzero : θ 0 i ≠ 0
  inside : LandsIn (K.e 0).left (H.bundle.opens j)
  rigid : θ 0 i * u (i,j) (of ℂ) (atGeneric U.expMap 0) = 1
  compatible : ∀ z, ∃ a, θ z a ≠ 0 ∧
    θ z a * u (a,K.index (multiplication F 1 z)) (of ℂ) (atGeneric U.expMap z) =
      (K.frame (multiplication F 1 z)).val

namespace Theta
variable {R e K} {j : H.I} (P : R.Theta e K j)

abbrev point (z : TorusSpace F) := atGeneric P.U.expMap z ≫ (R.π e).left

lemma generic (z : TorusSpace F) :
    atGeneric P.U.expMap z = (P.U.expMap z).left := Category.id_comp _

theorem point_base (z : TorusSpace F) : P.point z ≫ R.A.hom = specMap e := by
  rw [point,Category.assoc,(R.complexChange e).isPullback.w,← Category.assoc,P.generic,Over.w]
  exact Category.id_comp _

theorem point_doubled (z : TorusSpace F) :
    P.point z ≫ R.doubled = (K.e (multiplication F 1 z)).left := by
  let T := (R.complexChange e).pointEquiv
    (toUnit (Over.mk (ValuativeArc.genericPt (O := ℂ))) ≫ P.U.expMap z)
  have ht : P.point (2 • z) = (2 • T).left := by
    change ((R.complexChange e).pointEquiv
      (toUnit (Over.mk (ValuativeArc.genericPt (O := ℂ))) ≫ P.U.expMap (2 • z))).left = _
    rw [map_nsmul,AddMonObj.comp_nsmul,map_nsmul]
  have h : P.point (2 • z) = P.point z ≫ ((2 : ℕ) • 𝟙 R.A).left := by
    rw [ht,← Category.comp_id T,← AddMonObj.comp_nsmul]
    rfl
  change P.point z ≫ ((2 : ℕ) • 𝟙 R.A).left ≫ R.p.left = (K.e ((2 * 1 : ℕ) • z)).left
  rw [Nat.mul_one,← Category.assoc,← h]
  exact P.uniform _

theorem lattice : P.U.lattice = realLattice F Unit := by
  ext z
  rw [P.U.eq_zero_iff,← K.kernel]
  have hz : P.U.expMap z = P.U.expMap 0 ↔ K.e z = K.e 0 := by
    constructor
    · intro h
      apply Over.OverMorphism.ext
      rw [← P.uniform,← P.uniform]
      simp only [atGeneric,h]
    · intro h
      apply Over.OverMorphism.ext
      apply (R.complexChange e).isPullback.hom_ext
      · apply R.change.isPullback.hom_ext
        · have he : P.point z ≫ R.p.left = P.point 0 ≫ R.p.left := by
            rw [point,point,P.uniform,P.uniform,h]
          simpa only [point,P.generic] using he
        · rw [Category.assoc,Category.assoc,(R.complexChange e).isPullback.w,
            ← Category.assoc,← Category.assoc,Over.w,Over.w]
      · rw [Over.w,Over.w]
  simpa only [map_zero] using hz

variable (h : R.polarization.ParallelogramLaw)

def cover : (R.power h).Cover F (R.complexFibre e) j where
  base := specMap e
  π := R.π e
  change := integerChange (R.complexChange e)
  I := P.I
  L := P.bundle
  U := P.U
  χ := P.χ
  θ := P.θ
  coords := P.coords
  u := P.u
  frame := P.frame
  i := P.i
  nonzero := P.nonzero
  inside := by
    apply landsIn_preimage.mpr
    change LandsIn (P.point 0 ≫ R.doubled) (H.bundle.opens j)
    rw [P.point_doubled,map_zero]
    exact P.inside
  rigid := P.rigid

abbrev X := (P.cover h).model (R.power_lift h)
abbrev b := (P.cover h).fibre (R.power_lift h)

theorem embedding : (P.b h).embedding = e := by
  change (algebraMap ℂ ℂ).comp (Spec.preimage (specMap e)).hom = e
  rw [Spec.preimage_map]
  rfl

end Theta
end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
