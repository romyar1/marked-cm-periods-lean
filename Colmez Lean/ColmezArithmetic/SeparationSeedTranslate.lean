import ColmezArithmetic.SeparationSeedGenerate

/-!
# Basepoint-freeness by opposing translations

Given a section on a symmetric line, the products of its translates
by y and by −y are sections of twice its class. If each point
admits a pair of nonzero translates, these products generate.
-/
noncomputable section
open New New.Variety New.LineBundle CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum
variable {A : Over (Spec (of ℂ))} [IsAbelianScheme A] {I J : Type}
    {L : LineBundle A.left I} {M : LineBundle A.left J}
    {V : Type} [FinComplexSpace V] (U : Uniformisation A V)

omit [IsAbelianScheme A] in
theorem product_section {s : I → PointFn A.left} {t : J → PointFn A.left}
    (hs : L.IsSection s) (ht : M.IsSection t) :
    (L.mul M).IsSection fun i => s i.1 * t i.2 := by
  refine ⟨fun i => (hs.1 i.1).mul (ht.1 i.2),?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ B x hx hy
  obtain ⟨ha,hb⟩ := landsIn_inf.mp hx
  obtain ⟨hc,hd⟩ := landsIn_inf.mp hy
  simp [hs.2 a c B x ha hc,ht.2 b d B x hb hd,mul_mul_mul_comm]

def HasValue (L : LineBundle A.left I) (x : Spec (of ℂ) ⟶ A.left) : Prop :=
  ∃ (s : I → PointFn A.left) (i : I), L.IsSection s ∧ LandsIn x (L.opens i) ∧ s i (of ℂ) x ≠ 0

omit [IsAbelianScheme A] in
theorem HasValue.transfer {x : Spec (of ℂ) ⟶ A.left} (h : HasValue L x)
    (he : M.picClass = L.picClass) : HasValue M x := by
  obtain ⟨s,i,hs,hi,hn⟩ := h
  obtain ⟨j,hj⟩ := M.exists_landsIn x
  obtain ⟨u,hu⟩ := LineBundle.picClass_eq_iff.mp he
  obtain ⟨r,hr,hm,_⟩ := exists_section_mul (𝟙 A.left) hu.1 hs (h_fibre := by simp)
  simp only [Category.comp_id] at hm
  refine ⟨r,j,hr.1,hj,?_⟩
  rw [hm j i _ x hj hi]
  exact mul_ne_zero (hu.2 (j,i) _ x (landsIn_inf.mpr ⟨hj,hi⟩)).ne_zero hn

lemma translate_class (h : L.picClass.ParallelogramLaw) (a : ComplexPoint A) :
    (L.mul L).picClass =
      ((L.pull (translation a).left).mul (L.pull (translation (-a)).left)).picClass := by
  have hp := h (𝟙 A) (toUnit A ≫ a)
  have he : 𝟙 A - toUnit A ≫ a = translation (-a) := by
    simp [translation,sub_eq_add_neg,AddGrpObj.comp_neg]
  rw [he,atPoint_zero,atPoint_toUnit_comp_eq_zero,smul_zero,add_zero,add_zero] at hp
  simpa only [LineBundle.picClass_mul,← Pic.pull_picClass,Pic.atPoint,Over.id_left,
    Pic.pull_id,two_smul] using hp.symm

lemma generic_translate (z y : V) :
    atGeneric U.expMap z ≫ (translation (U.expMap y)).left = atGeneric U.expMap (z + y) := by
  simp only [atGeneric_eq,map_add,← Over.comp_left,translation,AddMonObj.comp_add,
    Category.comp_id,← Category.assoc]
  simp

set_option maxHeartbeats 1100000 in
theorem generated_by_translates
    (h : L.picClass.ParallelogramLaw) {s : I → PointFn A.left} (hs : L.IsSection s)
    (nz : ∀ z : V, ∃ y : V, ∃ i j : I,
      LandsIn (atGeneric U.expMap (z + y)) (L.opens i) ∧
      LandsIn (atGeneric U.expMap (z - y)) (L.opens j) ∧
      s i (of ℂ) (atGeneric U.expMap (z + y)) ≠ 0 ∧
      s j (of ℂ) (atGeneric U.expMap (z - y)) ≠ 0) :
    GeneratedPic A (2 • L.picClass) := by
  rw [two_smul,← LineBundle.picClass_mul]
  apply generated_of_uniform _ U
  intro z
  obtain ⟨y,i,j,hi,hj,h₁,h₂⟩ := nz z
  have hne : atGeneric U.expMap z ≫ (translation (-U.expMap y)).left =
      atGeneric U.expMap (z - y) := by
    rw [← map_neg,sub_eq_add_neg,generic_translate]
  apply HasValue.transfer _ (translate_class h (U.expMap y))
  refine ⟨_,(i,j),product_section (hs.pull _) (hs.pull _),?_,?_⟩
  · exact landsIn_inf.mpr ⟨landsIn_preimage.mpr (by rw [generic_translate]; exact hi),
      landsIn_preimage.mpr (by rw [hne]; exact hj)⟩
  · change s i (of ℂ) (_ ≫ (translation (U.expMap y)).left) *
      s j (of ℂ) (_ ≫ (translation (-U.expMap y)).left) ≠ 0
    rw [generic_translate,hne]
    exact mul_ne_zero h₁ h₂

end Colmez.Vacuum
