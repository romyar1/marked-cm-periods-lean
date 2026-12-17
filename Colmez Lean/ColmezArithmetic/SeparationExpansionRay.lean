import ColmezArithmetic.SeparationExpansionTaylor
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Formal rays and their first neighbourhoods

This file adapts the group-scheme argument of Axiom Math,
revision c578e9b1, Apache 2.0, from `New/Derivatives/Vacuum`.
The source ranges are `SignedOrdinaryDoubling.lean` 30–81,
`MarkedDivisionTaylorArc.lean` 17–33, and
`MarkedFormalTangent.lean` 16–210.
We keep the argument independent of signed charts.

Restriction to degree less than two determines a formal ray
that intertwines multiplication by two. On the square-zero
kernel of each successive truncation, doubling has multiplier two,
whereas rescaling the parameter by two has multiplier `2^n`.
-/
noncomputable section
open New NumberField CategoryTheory AlgebraicGeometry CommRingCat PowerSeries
open scoped Classical
namespace Colmez.Vacuum
namespace FormalRay


private abbrev R := PowerSeries ℂ
private abbrev I : Ideal R := Ideal.span {PowerSeries.X}
/-- The parameter ring modulo the first omitted power of the variable. -/
abbrev Trunc (n : ℕ) := PowerSeries ℂ ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries ℂ)) ^ n
/-- Restriction to the infinitesimal neighbourhood of order less than `n`. -/
abbrev trunc (n : ℕ) : PowerSeries ℂ →+* Trunc n := Ideal.Quotient.mk _
private abbrev step (n : ℕ) : Trunc (n+1) →+* Trunc n := Ideal.Quotient.factorPowSucc I n

/-- A truncated parameter series vanishes exactly when its retained coefficients vanish. -/
theorem mk_zero {n : ℕ} {a : R} : trunc n a = 0 ↔ ∀ j < n, coeff j a = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]

private theorem squareZero (n : ℕ) (hn : 1 ≤ n) : IsSqZeroExt (ofHom (step n)) where
  coe_surjective := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
  mul_eq_zero := by
    intro a b ha hb
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hb' : b ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp hb
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (show n + 1 ≤ n + n by omega)
      (by rw [pow_add]; exact Ideal.mul_mem_mul ha' hb')

private def scale (n : ℕ) : Trunc n →+* Trunc n :=
  Ideal.Quotient.lift _ ((trunc n).comp (PowerSeries.rescale 2)) fun a ha ↦ by
    apply mk_zero.mpr
    intro j hj
    rw [PowerSeries.coeff_rescale, (mk_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr ha)) j hj, mul_zero]

private theorem scale_top {n : ℕ} {x : Trunc (n+1)} (hx : step n x = 0) :
    scale (n+1) x = (2 : Trunc (n+1)) ^ n * x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have low := mk_zero.mp (show trunc n a = 0 from hx)
  change trunc (n+1) (PowerSeries.rescale 2 a) = _ * trunc (n+1) a
  have c : (2 : Trunc (n+1)) ^ n = trunc (n+1) (C ((2 : ℂ) ^ n)) := by simp [map_ofNat]
  rw [c, ← map_mul, ← sub_eq_zero, ← map_sub, mk_zero]
  intro j hj
  rw [map_sub, coeff_rescale, coeff_C_mul]
  rcases lt_or_eq_of_le (show j ≤ n by omega) with h | rfl
  · rw [low j h]; ring
  · ring

private theorem scale_fixed {n : ℕ} (hn : 2 ≤ n) {x : Trunc (n+1)} (hx : step n x = 0)
    (hd : scale (n+1) x = x + x) : x = 0 := by
  have eqn : ((2 : Trunc (n+1)) ^ n - 2) * x = 0 := by
    rw [sub_mul, ← scale_top hx, hd, two_mul, sub_self]
  have ne : (2 : ℂ) ^ n - 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa only [pow_one] using (show (2 : ℂ) ^ n ≠ 2 ^ 1 by
      exact_mod_cast (Nat.pow_right_injective (by decide : 1 < 2)).ne (show n ≠ 1 by omega))
  have unit := ne.isUnit.map ((trunc (n+1)).comp (PowerSeries.C (R := ℂ)))
  apply unit.mul_right_eq_zero.mp
  simpa only [RingHom.comp_apply, map_sub, map_pow, map_ofNat] using eqn


variable {S : Scheme.{0}} (s : Spec (of ℂ) ⟶ S)

private abbrev rayBase := specMap (PowerSeries.C (R := ℂ)) ≫ s
private abbrev finiteBase (n : ℕ) := specMap (trunc n) ≫ rayBase s
private abbrev restrictPoint (n : ℕ) : Over.mk (finiteBase s n) ⟶ Over.mk (rayBase s) :=
  Over.homMk (specMap (trunc n)) rfl

private theorem rescale_const (x : ℂ) : PowerSeries.rescale 2 (C x) = C x := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale]

private theorem scale_base (n : ℕ) :
    specMap (scale n) ≫ finiteBase s n = finiteBase s n := by
  unfold finiteBase rayBase
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  change trunc n (PowerSeries.rescale 2 (C x)) = trunc n (C x)
  rw [rescale_const]

private theorem rescale_base : specMap (PowerSeries.rescale (2 : ℂ)) ≫ rayBase s = rayBase s := by
  unfold rayBase
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x n
  exact congrArg (coeff n) (rescale_const x)

/-- For a smooth commutative group over a complex base point, doubling determines
all finite restrictions of a formal ray with trivial tangent. -/
private theorem restrict_eq_zero {G : Over S} [New.IsAbelianScheme G] {g : ℕ}
    (hd : SmoothOfRelativeDimension g G.hom) (y : Over.mk (rayBase s) ⟶ G)
    (ht : restrictPoint s 2 ≫ y = 0)
    (hD : (Over.homMk (specMap (PowerSeries.rescale (2 : ℂ))) (rescale_base s) :
      Over.mk (rayBase s) ⟶ Over.mk (rayBase s)) ≫ y = y + y) :
    ∀ n, restrictPoint s (n+2) ≫ y = 0 := by
  obtain ⟨U,z,m,chart⟩ := exists_isLieChart (O := ℤ) hd s
  intro n
  induction n with
  | zero => exact ht
  | succ n ih =>
    let N := n + 2
    let base := finiteBase s (N+1)
    let v : Over.mk base ⟶ G := restrictPoint s (N+1) ≫ y
    let ψ := ofHom (step N)
    let ρ := ofHom (scale (N+1))
    let : IsSqZeroExt ψ := squareZero N (by dsimp [N]; omega)
    have hv : IsInfinitesimal ψ v := by
      apply Over.OverMorphism.ext
      have hred := congrArg CommaMorphism.left ih
      change specMap (step N) ≫ specMap (trunc (N+1)) ≫ y.left = _
      have e : specMap (step N) ≫ specMap (trunc (N+1)) = specMap (trunc N) := by
        rw [← Spec.map_comp]
        rfl
      rw [← Category.assoc, e]
      change specMap (trunc N) ≫ y.left = (specMap (step N) ≫ base) ≫ _
      change specMap (trunc N) ≫ y.left = finiteBase s N ≫ _ at hred
      simpa only [base, finiteBase, ← Category.assoc, e] using hred
    have maps : Spec.map (ofHom ((trunc (N+1)).comp C)) ≫ s = base := by
      simp [base, finiteBase, rayBase, specMap]
    have hlie := chart maps
    have hid : Spec.map (𝟙 (of (Trunc (N+1)))) ≫ base = base := by simp
    have h0 := hlie.zero_landsIn hid
    let D : Over.mk base ⟶ Over.mk base := Over.homMk (Spec.map ρ) (scale_base s (N+1))
    have hcomp : D ≫ v = v + v := by
      rw [show v + v = restrictPoint s (N+1) ≫ (y + y) from (AddMonObj.comp_add ..).symm, ← hD]
      apply Over.OverMorphism.ext
      change specMap (scale (N+1)) ≫ specMap (trunc (N+1)) ≫ y.left =
        specMap (trunc (N+1)) ≫ specMap (PowerSeries.rescale (2 : ℂ)) ≫ y.left
      rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
      rfl
    have hα := IsEtaleChart.tangentCoords_comp (z := z) h0 hv D rfl
    rw [hcomp, hlie.tangentCoords_add hid hv hv] at hα
    exact hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h0 hv (funext fun i ↦
      scale_fixed (n := N) (by dsimp [N]; omega) (IsEtaleChart.map_tangentCoords_eq_zero h0 hv i)
        (congrFun hα.symm i))

/-- Formal scheme points in a common affine chart are determined by their
restrictions to the truncated parameter rings of arbitrarily large order. -/
private theorem eq_of_trunc {Y : Scheme.{0}} {a b : Spec (of R) ⟶ Y}
    {U : Y.Opens} (hU : IsAffineOpen U) (ha : LandsIn a U) (hb : LandsIn b U)
    (h : ∀ n, specMap (trunc (n+2)) ≫ a = specMap (trunc (n+2)) ≫ b) : a = b := by
  apply PointFn.point_eq_of_ofSection_eq hU ha hb
  intro f
  ext n
  have hn := congrArg (PointFn.ofSection f _) (h n)
  rw [PointFn.isRegularOn_ofSection f (ofHom (trunc (n+2))) a ha,
    PointFn.isRegularOn_ofSection f (ofHom (trunc (n+2))) b hb] at hn
  change trunc (n+2) (PointFn.ofSection f _ a) = trunc (n+2) (PointFn.ofSection f _ b) at hn
  have hz := mk_zero.mp ((map_sub (trunc (n+2)) _ _).trans (sub_eq_zero.mpr hn)) n (by omega)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Equality on the tangent neighbourhood suffices for two formal one-parameter
subgroups through the origin. It suffices that they intertwine doubling. -/
theorem eq_of_tangent {G : Over S} [New.IsAbelianScheme G] {g : ℕ}
    (hd : SmoothOfRelativeDimension g G.hom) (a b : Over.mk (rayBase s) ⟶ G)
    (ha : specMap (PowerSeries.rescale (2 : ℂ)) ≫ a.left = (a + a).left)
    (hb : specMap (PowerSeries.rescale (2 : ℂ)) ≫ b.left = (b + b).left)
    {U : G.left.Opens} (hU : IsAffineOpen U) (haU : LandsIn a.left U) (hbU : LandsIn b.left U)
    (ht : specMap (trunc 2) ≫ a.left = specMap (trunc 2) ≫ b.left) : a = b := by
  let D : Over.mk (rayBase s) ⟶ Over.mk (rayBase s) :=
    Over.homMk (specMap (PowerSeries.rescale (2 : ℂ))) (rescale_base s)
  have h₁ : D ≫ a = a + a := Over.OverMorphism.ext ha
  have h₂ : D ≫ b = b + b := Over.OverMorphism.ext hb
  have h₀ : restrictPoint s 2 ≫ a = restrictPoint s 2 ≫ b := Over.OverMorphism.ext ht
  have h := restrict_eq_zero s hd (a-b) (by rw [AddGrpObj.comp_sub, h₀, sub_self]) (by
    change D ≫ (a-b) = _
    rw [AddGrpObj.comp_sub, h₁, h₂]; abel)
  apply Over.OverMorphism.ext
  apply eq_of_trunc hU haU hbU
  intro n
  have hh := h n
  rw [AddGrpObj.comp_sub, sub_eq_zero] at hh
  exact congrArg CommaMorphism.left hh

end FormalRay

open CategoryTheory.Limits Filter Topology

/-- A scheme point representing the Taylor expansion of an analytic arc.
Every regular function near the centre is evaluated in all degrees. -/
def IsTaylorArc {Y : Scheme.{0}} (γ : ℂ → (Spec (of ℂ) ⟶ Y))
    (t : Spec (of (PowerSeries ℂ)) ⟶ Y) : Prop :=
  ∀ (U : Y.Opens) (f : PointFn Y), f.IsRegularOn U → LandsIn (γ 0) U →
    LandsIn t U ∧ f _ t = taylorAtZero fun z ↦ f _ (γ z)

/-- Pulling regular functions back to the arc, then taking their Taylor series,
defines a ring map on the local ring and hence a formal point of the scheme. -/
theorem exists_taylorArc {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    (hγ : HolomorphicAt γ 0) : ∃ t, IsTaylorArc γ t := by
  let x : Y := γ 0 (IsLocalRing.closedPoint ℂ)
  have near {U : Y.Opens} (hU : x ∈ U) : ∀ᶠ z in 𝓝 (0 : ℂ), LandsIn (γ z) U :=
    (hγ (PointFn.isRegularOn_ofSection 0) (landsIn_iff_mem.mpr hU)).1
  have analytic {U : Y.Opens} (hU : x ∈ U) (s : Γ(Y,U)) :
      AnalyticAt ℂ (fun z ↦ PointFn.ofSection s _ (γ z)) 0 :=
    (hγ (PointFn.isRegularOn_ofSection s) (landsIn_iff_mem.mpr hU)).2
  let G {U : Y.Opens} (hU : x ∈ U) : Γ(Y,U) →+* (PowerSeries ℂ) :=
    { toFun s := taylorAtZero fun z ↦ PointFn.ofSection s _ (γ z)
      map_one' := by
        have h : (fun z ↦ PointFn.ofSection (1 : Γ(Y,U)) _ (γ z)) =ᶠ[𝓝 0] fun _ ↦ 1 :=
          (near hU).mono fun z hz ↦ by simp [PointFn.ofSection_eq hz]
        rw [taylor_eq_of_germ h, taylorAtZero_const, map_one]
      map_mul' s u := by simpa using taylorAtZero_mul (analytic hU s) (analytic hU u)
      map_zero' := by simp
      map_add' s u := by simpa using taylorAtZero_add (analytic hU s) (analytic hU u) }
  let cocone : Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ Y.presheaf) :=
    { pt := of (PowerSeries ℂ)
      ι.app U := ofHom (G U.unop.property)
      ι.naturality _ W _ := hom_ext <| RingHom.ext fun _ ↦
        taylor_eq_of_germ ((near W.unop.property).mono fun _ ↦ PointFn.ofSection_map _ _) }
  let ψ : Y.presheaf.stalk x ⟶ of (PowerSeries ℂ) := colimit.desc _ cocone
  let t := Spec.map ψ ≫ Y.fromSpecStalk x
  refine ⟨t, fun U f hf hU ↦ ?_⟩
  have hx : x ∈ U := landsIn_iff_mem.mp hU
  have ht : LandsIn t U := (PointFn.landsIn_fromSpecStalk hx).comp _
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  refine ⟨ht, ?_⟩
  calc
    f _ t = PointFn.ofSection s _ t := (hs _ _ ht).symm
    _ = ψ (Y.presheaf.germ U x hx s) := by
      dsimp only [t]
      rw [PointFn.isRegularOn_ofSection s _ _ (PointFn.landsIn_fromSpecStalk hx), PointFn.ofSection_fromSpecStalk]
    _ = taylorAtZero fun z ↦ PointFn.ofSection s _ (γ z) := colimit.ι_desc_apply cocone ..
    _ = taylorAtZero fun z ↦ f _ (γ z) := taylor_eq_of_germ ((near hx).mono fun z ↦ hs _ _)

/-- Taylor points respect morphisms, including multiplication on the physical abelian scheme. -/
theorem IsTaylorArc.comp {Y Z : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    {t : Spec (of (PowerSeries ℂ)) ⟶ Y} (h : IsTaylorArc γ t) (g : Y ⟶ Z) :
    IsTaylorArc (fun z ↦ γ z ≫ g) (t ≫ g) := by
  intro U f hf hU
  exact h (g ⁻¹ᵁ U) (f.pull g) (hf.pull g) hU
/-- Two Taylor points of a single analytic arc agree on an affine neighbourhood. -/
theorem IsTaylorArc.unique {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    {t u : Spec (of (PowerSeries ℂ)) ⟶ Y} (ht : IsTaylorArc γ t) (hu : IsTaylorArc γ u) : t = u := by
  obtain ⟨U, hU, h₀⟩ := exists_isAffineOpen_landsIn (γ 0)
  exact PointFn.point_eq_of_ofSection_eq hU (ht _ _ (PointFn.isRegularOn_ofSection 0) h₀).1
    (hu _ _ (PointFn.isRegularOn_ofSection 0) h₀).1 fun s ↦
      (ht _ _ (PointFn.isRegularOn_ofSection s) h₀).2.trans (hu _ _ (PointFn.isRegularOn_ofSection s) h₀).2.symm

/-- Specializing the Taylor parameter to zero gives the actual centre. -/
theorem IsTaylorArc.at_zero {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    {t} (ht : IsTaylorArc γ t) : specMap PowerSeries.constantCoeff ≫ t = γ 0 := by
  obtain ⟨U,hU,h₀⟩ := exists_isAffineOpen_landsIn (γ 0)
  have h := (ht _ _ (PointFn.isRegularOn_ofSection 0) h₀).1
  refine PointFn.point_eq_of_ofSection_eq hU (h.comp _) h₀ fun s ↦ ?_
  rw [PointFn.isRegularOn_ofSection s (ofHom PowerSeries.constantCoeff) t h]
  change PowerSeries.constantCoeff (PointFn.ofSection s _ t) = _
  rw [(ht _ _ (PointFn.isRegularOn_ofSection s) h₀).2, constantCoeff_taylorAtZero]
/-- Substitution of a scalar multiple of the parameter on the analytic germ
corresponds to the power series rescaling on the formal point. -/
theorem IsTaylorArc.rescale {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)} {t}
    (ht : IsTaylorArc γ t) (a : ℂ) :
    IsTaylorArc (fun z ↦ γ (a * z)) (specMap (PowerSeries.rescale a) ≫ t) := by
  intro U f hf hU
  obtain ⟨h,he⟩ := ht U f hf (by simpa using hU)
  refine ⟨h.comp _, ?_⟩
  have nat := hf (ofHom (PowerSeries.rescale a)) t h
  change f _ (specMap (PowerSeries.rescale a) ≫ t) = PowerSeries.rescale a (f _ t) at nat
  rw [nat, he]
  exact (taylorAtZero_comp_mul a (fun z ↦ f _ (γ z))).symm

theorem constant_taylorArc {Y : Scheme.{0}} (p : Spec (of ℂ) ⟶ Y) :
    IsTaylorArc (fun _ ↦ p) (specMap (PowerSeries.C (R := ℂ)) ≫ p) := by
  intro U f hf hp
  refine ⟨hp.comp _, ?_⟩
  have nat := hf (ofHom (PowerSeries.C (R := ℂ))) p hp
  change f _ (specMap PowerSeries.C ≫ p) = PowerSeries.C (f _ p) at nat
  rw [nat, taylorAtZero_const]

end Colmez.Vacuum
