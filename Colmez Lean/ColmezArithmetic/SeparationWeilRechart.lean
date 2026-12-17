/-
Adapted from Axiom Math c578e9b1, New/Derivatives/Vacuum/
PhysicalSignedFrame.lean and GlobalCMModelToTheta.lean, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Vacuum.AlgebraicParallelogramSections

/-!
# A single chart around an entire section

A square and a cube which generate along the section trivialize the
original line on their common unit locus. Adjoining this open to the
atlas preserves the Picard class, even when the original chart index
is infinite.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry New New.Space New.Variety
namespace Colmez.Vacuum.Origin

private theorem section_unit_open {S X : Scheme.{0}} {o : S ⟶ X} {I : Type}
    {L : LineBundle X I} {v : I → PointFn X} (hs : L.IsSection v)
    (ho : (L.pull o).IsFrame (fun i ↦ (v i).pull o)) :
    ∃ U : X.Opens, LandsIn o U ∧ ∀ {Y : Scheme.{0}} (j : Y ⟶ X), LandsIn j U →
      (L.pull j).IsFrame (fun i ↦ (v i).pull j) := by
  choose b hb using fun i ↦ (hs.1 i).exists_ofSection
  let U := ⨆ i, X.basicOpen (b i)
  have incl (i) : X.basicOpen (b i) ≤ U := le_iSup (fun j : I ↦ X.basicOpen (b j)) i
  have origin : LandsIn o U := by
    apply le_of_cover (L.pull o).isOpenCover
    intro i A t ht _
    apply landsIn_preimage.mpr
    apply LandsIn.mono _ (incl i)
    apply (PointFn.landsIn_basicOpen (landsIn_preimage.mp ht) _).mpr
    rw [hb i _ _ (landsIn_preimage.mp ht)]
    exact ho.2 i A t ht
  refine ⟨U,origin,fun j hit ↦ ⟨hs.pull j,?_⟩⟩
  intro i B t ht
  have hi := landsIn_preimage.mp ht
  change IsUnit (v i B (t ≫ j))
  rw [← hb i B _ hi, ← PointFn.landsIn_basicOpen hi]
  intro x hx
  let y := (t ≫ j) x
  have residue (openSet : X.Opens) : LandsIn (X.fromSpecResidueField y) openSet ↔ y ∈ openSet :=
    landsIn_iff_mem.trans ((congrArg (fun z : X ↦ z ∈ openSet) (X.fromSpecResidueField_apply y _)).to_iff)
  have yi : LandsIn (X.fromSpecResidueField y) (L.opens i) := (residue _).mpr (hi hx)
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (show y ∈ U from (hit.comp t) hx)
  have ya := (residue _).mpr ha
  have ya' := ya.mono (X.basicOpen_le _)
  have hu := (PointFn.landsIn_basicOpen ya' (b a)).mp ya
  rw [hb a _ _ ya'] at hu
  change y ∈ X.basicOpen (b i)
  apply (residue (X.basicOpen (b i))).mp
  apply (PointFn.landsIn_basicOpen yi (b i)).mpr
  rw [hb i _ _ yi,hs.2 i a _ _ yi ya']
  exact (L.isUnit_transition yi ya').mul hu

/-- Two consecutive globally generated powers suffice. -/
theorem open_of_power_sections {S X : Scheme.{0}} {o : S ⟶ X} {I : Type} (L : LineBundle X I)
    (exts : ∀ n : ℕ, 2 ≤ n → ∃ t : (Fin n → I) → PointFn X, (L.pow n).IsSection t ∧
      ((L.pow n).pull o).IsFrame (fun i ↦ (t i).pull o)) :
    ∃ U : X.Opens, LandsIn o U ∧ ∃ w : I → PointFn U, (L.pull U.ι).IsFrame w := by
  obtain ⟨v,hv,hvo⟩ := exts 2 (by decide)
  obtain ⟨v',hv',hvo'⟩ := exts 3 (by decide)
  obtain ⟨U₂,o₂,w₂⟩ := section_unit_open hv hvo
  obtain ⟨U₃,o₃,w₃⟩ := section_unit_open hv' hvo'
  let U := U₂ ⊓ U₃
  have has : LandsIn o U := landsIn_inf.mpr ⟨o₂,o₃⟩
  have hit : LandsIn U.ι U := by simp [LandsIn]
  let ones : (LineBundle.one : LineBundle U Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  have vanish : ∀ (m : ℕ) (values : (Fin m → I) → PointFn U), ((L.pow m).pull U.ι).IsFrame values →
      m • (L.pull U.ι).picClass = 0 := by
    intro m values frame
    have h := (LineBundle.picClass_eq_iff.mpr ⟨_,frame.mul ones.inv⟩).trans LineBundle.picClass_one
    simpa only [← Pic.pull_picClass,LineBundle.picClass_pow,map_nsmul] using h
  have two := vanish 2 _ (w₂ U.ι (hit.mono inf_le_left))
  have three := vanish 3 _ (w₃ U.ι (hit.mono inf_le_right))
  have zero : (L.pull U.ι).picClass = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl,add_nsmul,two,zero_add,one_nsmul] at three
    exact three
  exact ⟨U, has, LineBundle.exists_isFrame_of_picClass_eq_zero zero⟩

set_option maxHeartbeats 1500000 in
/-- Enlarge the atlas of a line by one framed open. -/
theorem rechart {S X : Scheme.{0}} {o : S ⟶ X} {I : Type} (L : LineBundle X I)
    (U : X.Opens) (ho : LandsIn o U) (w : I → PointFn U) (hw : (L.pull U.ι).IsFrame w) :
    ∃ L' : LineBundle X (Option I), L'.picClass = L.picClass ∧ LandsIn o (L'.opens none) := by
  classical
  let liftU {B : CommRingCat} (x : Spec B ⟶ X) (hx : LandsIn x U) : Spec B ⟶ U :=
    IsOpenImmersion.lift U.ι x (by
      rw [U.range_ι]
      rintro _ ⟨b, rfl⟩
      exact hx (TopologicalSpace.Opens.mem_top b))
  have liftU_fac {B : CommRingCat} (x : Spec B ⟶ X) (hx : LandsIn x U) :
      liftU x hx ≫ U.ι = x := IsOpenImmersion.lift_fac ..
  have liftU_comp {B C : CommRingCat} (φ : B ⟶ C) (x : Spec B ⟶ X) (hx : LandsIn x U) :
      liftU (Spec.map φ ≫ x) (hx.comp _) = Spec.map φ ≫ liftU x hx := by
    apply (cancel_mono U.ι).mp
    rw [liftU_fac (Spec.map φ ≫ x) (hx.comp _), Category.assoc, liftU_fac x hx]
  have liftU_lands {B : CommRingCat} {x : Spec B ⟶ X} (hx : LandsIn x U)
      {V : X.Opens} (hV : LandsIn x V) : LandsIn (liftU x hx) (U.ι ⁻¹ᵁ V) :=
    landsIn_preimage.mpr (by rw [liftU_fac x hx]; exact hV)
  let v (i : I) : PointFn X := fun B x ↦ if hx : LandsIn x U then w i B (liftU x hx) else 0
  let vInv (i : I) : PointFn X :=
    fun B x ↦ if hx : LandsIn x U then Ring.inverse (w i B (liftU x hx)) else 0
  have hv_unit (i : I) {B : CommRingCat} {x : Spec B ⟶ X}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : IsUnit (v i B x) := by
    simp only [v, dite_eq_left hx]
    exact hw.2 i B (liftU x hx) (liftU_lands hx hi)
  have hv_mul_vInv (i : I) {B : CommRingCat} {x : Spec B ⟶ X}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : v i B x * vInv i B x = 1 := by
    have hu : IsUnit (w i B (liftU x hx)) := hw.2 i B (liftU x hx) (liftU_lands hx hi)
    simp only [v, vInv, dite_eq_left hx]
    exact Ring.mul_inverse_cancel _ hu
  have hvInv_mul_v (i : I) {B : CommRingCat} {x : Spec B ⟶ X}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : vInv i B x * v i B x = 1 := by
    rw [mul_comm]
    exact hv_mul_vInv i hx hi
  have hv_trans (i j : I) {B : CommRingCat} {x : Spec B ⟶ X}
      (hi : LandsIn x (L.opens i)) (hj : LandsIn x (L.opens j)) (hx : LandsIn x U) :
      L.transition i j B x * v j B x = v i B x := by
    simp only [v, dite_eq_left hx]
    have htr := hw.1.2 i j B (liftU x hx) (liftU_lands hx hi) (liftU_lands hx hj)
    change w i B (liftU x hx) = L.transition i j B (liftU x hx ≫ U.ι) * w j B (liftU x hx) at htr
    rw [liftU_fac x hx] at htr
    exact htr.symm
  have hv_reg (i : I) : (v i).IsRegularOn (L.opens i ⊓ U) := by
    intro B C φ x hit
    obtain ⟨hi, hx⟩ := landsIn_inf.mp hit
    simp only [v, dite_eq_left hx, dite_eq_left (hx.comp _)]
    rw [liftU_comp φ x hx]
    exact hw.1.1 i φ (liftU x hx) (liftU_lands hx hi)
  have hvInv_reg (i : I) : (vInv i).IsRegularOn (U ⊓ L.opens i) := by
    intro B C φ x hit
    obtain ⟨hx, hi⟩ := landsIn_inf.mp hit
    have hu : IsUnit (v i B x) := hv_unit i hx hi
    have hmap : v i C (Spec.map φ ≫ x) = φ.hom (v i B x) := hv_reg i φ x (landsIn_inf.mpr ⟨hi, hx⟩)
    apply (hu.map φ.hom).mul_left_cancel
    calc φ.hom (v i B x) * vInv i C (Spec.map φ ≫ x)
        = v i C (Spec.map φ ≫ x) * vInv i C (Spec.map φ ≫ x) := by rw [hmap]
      _ = 1 := hv_mul_vInv i (hx.comp _) (hi.comp _)
      _ = φ.hom (v i B x * vInv i B x) := by rw [hv_mul_vInv i hx hi, map_one]
      _ = φ.hom (v i B x) * φ.hom (vInv i B x) := map_mul φ.hom _ _
  let opens' : Option I → X.Opens
    | none => U
    | some i => L.opens i
  let trans' : Option I → Option I → PointFn X
    | none, none => 1
    | some i, some j => L.transition i j
    | some i, none => v i
    | none, some j => vInv j
  let L' : LineBundle X (Option I) :=
    { opens := opens'
      transition := trans'
      cover := top_le_iff.mp (L.cover ▸ iSup_le fun i ↦ le_iSup opens' (some i))
      regular := fun a b ↦ by
        cases a with
        | none =>
          cases b with
          | none => intro _ _ _ _ _; exact (map_one _).symm
          | some j => exact hvInv_reg j
        | some i =>
          cases b with
          | none => exact hv_reg i
          | some j => exact L.regular i j
      transition_self := fun a B x ha ↦ by
        cases a with
        | none => rfl
        | some i => exact L.transition_self i B x ha
      transition_trans := fun a b c B x ha hb hc ↦ by
        cases a with
        | none =>
          cases b with
          | none =>
            cases c with
            | none => exact mul_one 1
            | some k => exact one_mul _
          | some j =>
            cases c with
            | none => exact hvInv_mul_v j ha hb
            | some k =>
              apply (hv_unit j ha hb).mul_left_cancel
              calc v j B x * (vInv j B x * L.transition j k B x)
                  = (v j B x * vInv j B x) * L.transition j k B x := by rw [mul_assoc]
                _ = L.transition j k B x := by rw [hv_mul_vInv j ha hb, one_mul]
                _ = v j B x * vInv k B x := by
                    apply (hv_unit k ha hc).mul_right_cancel
                    rw [mul_assoc, hvInv_mul_v k ha hc, mul_one, hv_trans j k hb hc ha]
        | some i =>
          cases b with
          | none =>
            cases c with
            | none => exact mul_one _
            | some k =>
              apply (hv_unit k hb hc).mul_right_cancel
              rw [mul_assoc, hvInv_mul_v k hb hc, mul_one, hv_trans i k ha hc hb]
          | some j =>
            cases c with
            | none => exact hv_trans i j ha hb hc
            | some k => exact L.transition_trans i j k B x ha hb hc }
  have hiso : L'.IsIsomorphic L := by
    refine ⟨fun p ↦ L'.transition p.1 (some p.2), ⟨fun p ↦ L'.regular p.1 (some p.2),
      fun p q B x hp hq ↦ ?_⟩, fun p B x hp ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
      obtain ⟨hq1, hq2⟩ := landsIn_inf.mp hq
      change L'.transition p.1 (some p.2) B x =
        (L'.transition p.1 q.1 B x * L.transition q.2 p.2 B x) * L'.transition q.1 (some q.2) B x
      have h1 := L'.transition_trans p.1 q.1 (some q.2) B x hp1 hq1 hq2
      have h2 := L'.transition_trans p.1 (some q.2) (some p.2) B x hp1 hq2 hp2
      calc L'.transition p.1 (some p.2) B x
          = L'.transition p.1 (some q.2) B x * L.transition q.2 p.2 B x := h2.symm
        _ = (L'.transition p.1 q.1 B x * L'.transition q.1 (some q.2) B x) * L.transition q.2 p.2 B x := by
            rw [h1]
        _ = (L'.transition p.1 q.1 B x * L.transition q.2 p.2 B x) * L'.transition q.1 (some q.2) B x := by
            ring
    · obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
      exact L'.isUnit_transition hp1 hp2
  have hpic : L'.picClass = L.picClass := LineBundle.picClass_eq_iff.mpr hiso
  exact ⟨L', hpic, ho⟩

theorem origin_power_frame {S X : Scheme.{0}} {z : S ⟶ X} {I : Type}
    (L : LineBundle X I) {r : I → PointFn S} (hr : (L.pull z).IsFrame r) (m : ℕ) :
    ((L.pow m).pull z).IsFrame (fun j B t ↦ ∏ a, r (j a) B t) := by
  have land (j : Fin m → I) (B : CommRingCat) (t : Spec B ⟶ S) (ht : LandsIn t (((L.pow m).pull z).opens j))
      (a : Fin m) : LandsIn t ((L.pull z).opens (j a)) :=
    landsIn_preimage.mpr ((landsIn_iInf _).mp (landsIn_preimage.mp ht) a)
  refine ⟨⟨fun j B C f t ht ↦ ?_, fun j k B t hj hk ↦ ?_⟩, fun j B t hj ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl fun a _ ↦ hr.1.1 (j a) f t (land _ _ _ ht a)
  · simp only [LineBundle.pull, LineBundle.pow, LineBundle.pi_transition, PointFn.pull,
      Finset.prod_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hr.1.2 _ _ _ _ (land _ _ _ hj a) (land _ _ _ hk a)
  · exact IsUnit.prod_univ_iff.mpr fun a ↦ hr.2 _ _ _ (land _ _ _ hj a)

end Colmez.Vacuum.Origin
