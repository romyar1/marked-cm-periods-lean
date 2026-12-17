/-
The ideal and flat gluing lemmas are adapted from Axiom Math,
New/Derivatives/Vacuum/PrincipalThetaModel.lean, lines 63–75
and 132–239 at c578e9b1b80b7d649bde82eb8f0ff02d176ae301,
Apache-2.0. See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
We work over any maximal ideal using its test ring quotient directly.
-/
import ColmezArithmetic.SeparationVacuumSection
import Lib.General.NumberTheory.SUnitsAndClassNumber
import Lib.Shimura.ThetaGroup

/-!
# An integral generator on the original abelian scheme

Once the pushforward of the line is free of rank one, its basis
survives in every closed fibre. Vanishing on all test rings over a
maximal ideal puts every coefficient in the extended ideal. Dividing
by a suitable fractional scalar would contradict primitivity.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New
open scoped Classical
namespace Colmez.Vacuum.IntegralSection
variable {K : Type} [Field K] [NumberField K]
theorem exists_coefficients_of_prime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ht : m ≠ ⊤) :
    ∃ d a : 𝓞 K, d ≠ 0 ∧ ¬ d ∣ a ∧
      ∀ (B : CommRingCat.{0}) (b : 𝓞 K →+* B) (v : B), v ∈ m.map b → b d ∣ b a * v := by
  obtain ⟨n, hn, d, hd⟩ := New.exists_ideal_pow_eq_span_singleton m
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨a, ha, hnot⟩ := m.exists_mem_pow_notMem_pow_succ hm ht j
  have hd0 : d ≠ 0 := by
    intro h
    exact pow_ne_zero _ hm (by simpa [h] using hd)
  refine ⟨d, a, hd0, fun h ↦ hnot (hd ▸ Ideal.mem_span_singleton.mpr h), fun B b v hv ↦ ?_⟩
  have hb := Ideal.mul_mem_mul (Ideal.mem_map_of_mem b ha) hv
  rw [← Ideal.map_mul, ← pow_succ, hd, Ideal.map_span, Set.image_singleton] at hb
  exact Ideal.mem_span_singleton.mp hb

private abbrev valueMap {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R))
    {B : CommRingCat} (x : Spec B ⟶ X) : R →+* B := (Spec.preimage (x ≫ π)).hom

private theorem valueMap_comp {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R))
    {B C : CommRingCat} (x : Spec B ⟶ X) (f : B ⟶ C) (r : R) :
    valueMap π (Spec.map f ≫ x) r = f (valueMap π x r) := by
  simp [valueMap, Category.assoc, Spec.preimage_comp]

/-- Over the generic fibre a nonzero coefficient is invertible. Flatness of X
over the integers then permits cancellation between regular functions on any open. -/
private theorem cancel_on_open {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (𝓞 K))) [Flat π]
    {d : 𝓞 K} (hd : d ≠ 0) {U : X.Opens} {r s : PointFn X}
    (hr : r.IsRegularOn U) (hs : s.IsRegularOn U)
    (eq : ∀ (B : CommRingCat) (x : Spec B ⟶ X), LandsIn x U →
      valueMap π x d * r B x = valueMap π x d * s B x)
    (B : CommRingCat) (x : Spec B ⟶ X) (hx : LandsIn x U) : r B x = s B x := by
  let j := specMap (algebraMap (𝓞 K) K)
  have : IsDominant j := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (by
      change RingHom.ker (algebraMap (𝓞 K) K) ≤ _
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective (𝓞 K) K)]
      exact bot_le)⟩
  have : IsSchemeTheoreticallyDominant j := .of_isDominant _
  let f := pullback.fst π j
  apply hr.ext_of_dominant_of_isOpenCover f hs isOpenCover_top _ B x hx
  intro _ C y hy _
  have e : (y ≫ f) ≫ π = (y ≫ pullback.snd π j) ≫ j := by
    simp only [f, Category.assoc, pullback.condition]
  have hu : IsUnit (valueMap π (y ≫ f) d) := by
    simp only [valueMap, e, Spec.preimage_comp, j, specMap, Spec.preimage_map, CommRingCat.hom_comp,
      RingHom.comp_apply, CommRingCat.hom_ofHom]
    exact (isUnit_iff_ne_zero.mpr (IsFractionRing.injective (𝓞 K) K |>.ne hd)).map
      (Spec.preimage (y ≫ pullback.snd π j)).hom
  exact hu.mul_left_cancel (eq C (y ≫ f) hy)

private lemma scalar_regular {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R)) (a : R) :
    PointFn.IsRegularOn (X := X) (fun _ x ↦ valueMap π x a) ⊤ :=
  fun _ _ f x _ ↦ valueMap_comp π x f a

/-- Local divisibility on all affine points glues to an actual regular quotient
on the entire trivializing open. This works for nonaffine opens as well. -/
private theorem divide_regular {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (𝓞 K))) [Flat π]
    {U : X.Opens} {s : PointFn X} (hs : s.IsRegularOn U) {d a : 𝓞 K} (hd : d ≠ 0)
    (div : ∀ (B : CommRingCat) (x : Spec B ⟶ X), LandsIn x U →
      valueMap π x d ∣ valueMap π x a * s B x) :
    ∃ v : Γ(X, U), ∀ (B : CommRingCat) (x : Spec B ⟶ X), LandsIn x U →
      valueMap π x d * PointFn.ofSection v B x = valueMap π x a * s B x := by
  classical
  let Y := U.toScheme
  let q := U.ι ≫ π
  let c (V : Y.affineOpens) := V.2.fromSpec
  choose v hv using fun V : Y.affineOpens ↦ div _ (c V ≫ U.ι) landsIn_comp_incl
  let F (V : Y.affineOpens) : PointFn Y := PointFn.ofSection (v V)
  have loc (V : Y.affineOpens) (B : CommRingCat) (y : Spec B ⟶ Y) (hy : LandsIn y V.val) :
      valueMap q y d * F V B y = valueMap q y a * s B (y ≫ U.ι) := by
    let g := PointFn.evalSection y hy
    have e : Spec.map g ≫ c V = y := PointFn.map_evalSection_fromSpec V.2 hy
    have h := congrArg (fun b ↦ g b) (hv V).symm
    rw [map_mul, map_mul] at h
    rw [← e]
    rw [valueMap_comp, valueMap_comp,
      show F V B (Spec.map g ≫ c V) = g (v V) from PointFn.ofSection_map_fromSpec V.2 _ g,
      Category.assoc, hs g (c V ≫ U.ι) landsIn_comp_incl]
    simpa only [valueMap, q, Category.assoc] using h
  obtain ⟨w, hw⟩ := PointFn.exists_ofSection_glue (U := ⊤) (𝟙 Y) (iSup_affineOpens_eq_top Y) F
    (fun V ↦ (PointFn.isRegularOn_ofSection (v V)).mono inf_le_right) (by
      intro V W B y z eq _ hy hz
      have e : y = z := by simpa using eq
      subst z
      apply cancel_on_open q hd ((PointFn.isRegularOn_ofSection (v V)).mono inf_le_left)
        ((PointFn.isRegularOn_ofSection (v W)).mono inf_le_right) _ B y (landsIn_inf.mpr ⟨hy, hz⟩)
      intro C t ht
      exact (loc V C t (landsIn_inf.mp ht).1).trans (loc W C t (landsIn_inf.mp ht).2).symm)
  refine ⟨U.topIso.hom w, fun B x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : Spec B ⟶ Y, y ≫ U.ι = x :=
    ⟨_, IsOpenImmersion.lift_fac U.ι x (by simpa [Set.range_subset_iff] using fun z ↦ hx (TopologicalSpace.Opens.mem_top z))⟩
  rw [PointFn.ofSection_topIso_hom,
    show valueMap π (y ≫ U.ι) = valueMap q y by simp only [valueMap, q, Category.assoc]]
  have hl := ((scalar_regular q d).mul (PointFn.isRegularOn_ofSection w)).mono (show (⊤ : Y.Opens) ≤ ⊤ ⊓ ⊤ from le_inf le_rfl le_rfl)
  have hr := ((scalar_regular q a).mul (hs.pull U.ι)).mono (show (⊤ : Y.Opens) ≤ ⊤ ⊓ U.ι ⁻¹ᵁ U by simp)
  apply hl.ext_of_dominant_of_isOpenCover (𝟙 Y) hr (iSup_affineOpens_eq_top Y) _ B y landsIn_top
  intro V C t _ ht
  have he : PointFn.ofSection w C t = F V C t := by simpa using hw V C t landsIn_top ht
  change valueMap q (t ≫ 𝟙 _) d * PointFn.ofSection w C (t ≫ 𝟙 _) =
    valueMap q (t ≫ 𝟙 _) a * s C ((t ≫ 𝟙 _) ≫ U.ι)
  simpa only [Category.comp_id, he] using loc V C t ht


variable {A : Over (Spec (CommRingCat.of (𝓞 K)))} [IsAbelianScheme A] {I : Type}
    (L : LineBundle A.left I) (b : Module.Basis Unit (𝓞 K) (L.H0 (𝓞 K)))

/-- Divide an integral section by a scalar by gluing the regular local quotients. -/
theorem exists_divided_section (s : L.H0 (𝓞 K)) {d a : 𝓞 K} (hd : d ≠ 0)
    (hdiv : ∀ (i : I) (B : CommRingCat) (x : Spec B ⟶ A.left), LandsIn x (L.opens i) →
      valueMap A.hom x d ∣ valueMap A.hom x a * s.val i B x) :
    ∃ w : L.H0 (𝓞 K), d • w = a • s := by
  classical
  choose v lift using fun i ↦ divide_regular A.hom ((s.property.1).1 i) hd (hdiv i)
  let t (i : I) : PointFn A.left := PointFn.ofSection (v i)
  have hsec : L.IsSection t := by
    refine ⟨fun i ↦ PointFn.isRegularOn_ofSection _, fun i j B x hi hj ↦ ?_⟩
    let U := L.opens i ⊓ L.opens j
    have hreg : (L.transition i j * t j).IsRegularOn U :=
      ((L.regular i j).mul (PointFn.isRegularOn_ofSection (v j))).mono (le_inf le_rfl inf_le_right)
    apply cancel_on_open A.hom hd ((PointFn.isRegularOn_ofSection (v i)).mono inf_le_left) hreg _ B x
      (landsIn_inf.mpr ⟨hi, hj⟩)
    intro C y hy
    obtain ⟨hyi, hyj⟩ := landsIn_inf.mp hy
    change _ = _ * (L.transition i j C y * t j C y)
    rw [lift i _ _ hyi, (s.property.1).2 _ _ _ _ hyi hyj, mul_left_comm, ← lift j _ _ hyj, mul_left_comm]
  let w : L.H0 (𝓞 K) := ⟨t, hsec, fun i _ _ h ↦ PointFn.ofSection_eq_zero h _⟩
  exact ⟨w, Variety.H0_ext fun _ _ B x hx ↦ lift _ B x hx⟩

theorem basis_survives (P : Ideal (𝓞 K)) (hp : P.IsMaximal) :
    ∃ (B : CommRingCat) (x : Spec B ⟶ A.left) (i : I),
      (∀ r ∈ P, valueMap A.hom x r = 0) ∧ (b ()).val i B x ≠ 0 := by
  by_contra ha
  push Not at ha
  have hn : P ≠ ⊥ := by
    intro h
    apply b.ne_zero ()
    refine Variety.H0_ext fun {i} _ _ B x _ => ha B x i ?_
    simp [h]
  obtain ⟨d,a,hd,hnot,hall⟩ := exists_coefficients_of_prime P hn hp.ne_top
  have hm (i : I) (B : CommRingCat) (x : Spec B ⟶ A.left) (hx : LandsIn x (L.opens i)) :
      (b ()).val i B x ∈ P.map (valueMap A.hom x) := by
    let J := P.map (valueMap A.hom x)
    let f : B ⟶ CommRingCat.of (B ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change f ((b ()).val i B x) = 0
    rw [← (b ()).property.1.1 i f x hx]
    apply ha
    intro r hr
    rw [valueMap_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  obtain ⟨w,hw⟩ := exists_divided_section L (b ()) hd fun i B x hx => hall B _ _ (hm i B x hx)
  apply hnot
  refine ⟨b.repr w (),?_⟩
  simpa using (congrArg (fun t => b.repr t ()) hw).symm

def ofBasis : IntegralSection A where
  I := I
  bundle := L
  basis := b
  S := b ()
  survives := basis_survives L b

end Colmez.Vacuum.IntegralSection
