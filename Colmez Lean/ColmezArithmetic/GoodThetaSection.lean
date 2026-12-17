import ColmezArithmetic.GoodThetaTorsion

/-!
# A normalized integral theta translate without global generation
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety Colmez.Vacuum CategoryTheory AlgebraicGeometry CommRingCat Complex
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped Classical

variable {V O : Type} [FinComplexSpace V] [CommRing O] [ValuativeArc O]
    {A : Over (Spec (of O))} [AddObj A] {I : Type} {L : LineBundle A.left I}
    (u : V →+ (𝟙_ (Over (Spec (of O))) ⟶ A))
    (F : AnalyticFrame (atGeneric u) L) (a : V) {w : I × I → PointFn A.left}
    (hw : (L.mul (L.pull (translation (u a)).left).inv).IsFrame w)
    {Λ : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}
    (hker : ∀ l ∈ Λ, u l = 0) (ha : F.Multiplier Λ B χ)

variable [IsFullRankLattice Λ] (hB : IsAppellHumbert (L := Λ) B χ)
    (hol : ∀ z, HolomorphicAt (atGeneric u) z)

include hol hker hB ha in
theorem translated_section
    {n : ℕ} (hn : n ≠ 0) (hp : n • a ∈ Λ) (hχ : IsOfFinOrder (χ (n • a)))
    (hk : L.picClass.pairing (toUnit A ≫ u a) (𝟙 A) = 0) (s : L.H0 O) :
    ∃ r : L.H0 O, ∀ z i j, LandsIn (atGeneric u z) (L.opens i) →
      LandsIn (atGeneric u (z+a)) (L.opens j) →
      F.value z i * r.val i (of ℂ) (atGeneric u z) =
        exp (-(B a z + B a a / 2)) *
          (F.value (z+a) j * s.val j (of ℂ) (atGeneric u (z+a))) := by
  obtain ⟨Φ,w,hw,hpull⟩ := (exists_isTranslationLift_iff (L := L) (z := u a)).mpr hk
  have hper (l : V) (hl : l ∈ Λ) (z : V) :
      atGeneric u (z+l) = atGeneric u z := atGeneric_add_of_map_eq_zero u (hker _ hl) z
  obtain ⟨c,_,hc⟩ := coefficient F (generic_add u a) hw hol hper hB ha
  obtain ⟨d,hd⟩ := unit_of_frame u F a hw hker ha hc hn hp hχ
  refine ⟨(↑d⁻¹ : O) • Φ s,fun z i j hi hj => ?_⟩
  have hs : ((↑d⁻¹ : O) • Φ s : L.H0 O).val i (of ℂ) (atGeneric u z) =
      algebraMap O ℂ (↑d⁻¹ : O) * (Φ s).val i (of ℂ) (atGeneric u z) := by
    simp [H0_smul,atGeneric,ValuativeArc.genericPt_eq]
  have he := hpull s i j (of ℂ) (atGeneric u z) hi (by rwa [← generic_add u a])
  rw [hs,he,← generic_add u a,mul_left_comm,← mul_assoc (F.value z i),hc z i j hi hj,← hd]
  simp only [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]


end Colmez.Local.ThetaLift
