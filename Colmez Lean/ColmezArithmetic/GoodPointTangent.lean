import ColmezArithmetic.GoodPointUniversal
import ColmezArithmetic.GoodPointJet
import Lib.CM.Colmez.ChartChange

/-!
# Specializing the universal point to a vector over the dual numbers
-/

noncomputable section
namespace Colmez.Local.SeriesPoint

open New CategoryTheory AlgebraicGeometry CommRingCat MvPowerSeries
open scoped Classical

open New.Arakelov PointFn TrivSqZeroExt

variable {R K T I : Type} [CommRing R] [CommRing K] {B : CommRingCat}
    {A : Over (Spec B)} [AddObj A] (b : B ⟶ of R) (φ : R →+* K)

abbrev dualBase : Spec (of (TrivSqZeroExt K K)) ⟶ Spec B :=
  Spec.map (b ≫ ofHom φ ≫ ofHom (inlHom K K))

def basePoint : Over.mk (dualBase b φ) ⟶ Over.mk (Spec.map b) :=
  Over.homMk (Spec.map (ofHom φ ≫ ofHom (inlHom K K))) (by
    change Spec.map _ ≫ Spec.map b = dualBase b φ
    rw [dualBase,← Spec.map_comp])

private theorem zero_pullback {U V : CommRingCat} {s : Spec U ⟶ Spec B}
    {t : Spec V ⟶ Spec B} {ψ : U ⟶ V} (f : Over.mk t ⟶ Over.mk s)
    (hf : f.left = Spec.map ψ) {y : Over.mk s ⟶ A} (hy : f ≫ y = 0) :
    IsInfinitesimal ψ y := by
  let g : Over.mk (Spec.map ψ ≫ s) ⟶ Over.mk s := Over.homMk (Spec.map ψ) rfl
  have h : f ≫ y = f ≫ (0 : Over.mk s ⟶ A) := hy.trans (comp_zero _).symm
  have hleft : f.left ≫ y.left = f.left ≫ (0 : Over.mk s ⟶ A).left :=
    congrArg (fun z : Over.mk t ⟶ A => z.left) h
  rw [hf] at hleft
  have he : g ≫ y = g ≫ (0 : Over.mk s ⟶ A) := Over.OverMorphism.ext hleft
  exact he.trans (comp_zero _)

variable {b} in
theorem Based.infinitesimal {y : disc b I ⟶ A} (hy : Based y) :
    IsInfinitesimal (ofHom (constantCoeff (σ := I) (R := R))) y :=
  zero_pullback (origin b I) rfl hy

variable [Fintype T] (v : T → K)

def jetPoint : Over.mk (dualBase b φ) ⟶ disc b T :=
  Over.homMk (Spec.map (ofHom (jet φ v))) (by
    change Spec.map _ ≫ Spec.map (b ≫ ofHom (C (σ := T) (R := R))) = dualBase b φ
    rw [dualBase,← Spec.map_comp,Category.assoc]
    have h : ofHom (C (σ := T) (R := R)) ≫ ofHom (jet φ v) =
        ofHom φ ≫ ofHom (inlHom K K) :=
      CommRingCat.hom_ext (RingHom.ext (fun r => jet_C φ v r))
    rw [h])

variable {b}

theorem jet_infinitesimal {y : disc b T ⟶ A} (hy : Based y) :
    IsInfinitesimal (dualFst K) (jetPoint b φ v ≫ y) :=
  hy.infinitesimal.precomp (jetPoint b φ v) (χ := ofHom (jet φ v)) rfl (ofHom φ)
    (CommRingCat.hom_ext (RingHom.ext (fun _ => rfl)))

namespace Chart
variable (Q : Chart b A T) [IsLocalRing R]

theorem jet_coords {y : disc b T ⟶ A} (hy : Based y) (t : T) :
    tangentCoords Q.z (jetPoint b φ v ≫ y) t = jet φ v (Q.coords y t) := by
  have h₀ := isRegularOn_ofSection (Q.z t) (ofHom φ ≫ ofHom (inlHom K K))
    (0 : Over.mk (Spec.map b) ⟶ A).left Q.zero
  change ofSection (Q.z t) _ (basePoint b φ ≫ (0 : Over.mk (Spec.map b) ⟶ A)).left =
    (inl (φ (Q.center t)) : TrivSqZeroExt K K) at h₀
  rw [comp_zero] at h₀
  rw [tangentCoords,coords,map_sub,jet_C,h₀]
  exact congrArg (fun a => a - (inl (φ (Q.center t)) : TrivSqZeroExt K K))
    (isRegularOn_ofSection (Q.z t) (ofHom (jet φ v)) y.left (Q.lands hy))

theorem jet_universal (t : T) :
    tangentCoords Q.z (jetPoint b φ v ≫ Q.universal) t = inr (v t) := by
  rw [Q.jet_coords φ v Q.universal_based,Q.universal_coord,jet_X]

end Chart

end Colmez.Local.SeriesPoint
