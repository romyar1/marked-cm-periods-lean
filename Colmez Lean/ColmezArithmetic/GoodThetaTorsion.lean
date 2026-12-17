import ColmezArithmetic.GoodThetaCoefficient
import ColmezArithmetic.GoodThetaOrbit

/-!
# The translation scalar is a unit on the integral model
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

theorem generic_add (z : V) :
    atGeneric u (z+a) = atGeneric u z ≫ (translation (u a)).left := by
  simp [← Over.comp_left,atGeneric,comp_add]

include hw hker ha in
theorem unit_of_frame {c : ℂ}
    (hc : ∀ z i j, LandsIn (atGeneric u z) (L.opens i) → LandsIn (atGeneric u (z+a)) (L.opens j) →
      F.value z i * w (i,j) (of ℂ) (atGeneric u z) =
        c * exp (-(B a z + B a a / 2)) * F.value (z+a) j)
    {n : ℕ} (hn : n ≠ 0) (hp : n • a ∈ Λ) (hχ : IsOfFinOrder (χ (n • a))) :
    ∃ e : Oˣ, algebraMap O ℂ e = c := by
  choose b hb using fun x : 𝟙_ (Over (Spec (of O))) ⟶ A => L.exists_landsIn x.left
  let j (m : ℕ) := b (u (m • a))
  have hj (m : ℕ) : LandsIn (u (m • a)).left (L.opens (j m)) := hb _
  have ht (m : ℕ) : LandsIn (atGeneric u (m • a)) (L.opens (j m)) := (hj m).comp _
  let x (m : ℕ) := F.value (m • a) (j m)
  refine unit_of_coefficient B a x hn hχ (F.nonzero _ _ (ht 0)) ?_ ?_
  · have hj' : j n = j 0 := by simp only [j,hker _ hp,zero_smul,map_zero]
    have h₀ := ht 0
    rw [zero_smul] at h₀
    simpa only [x,hj',zero_smul,zero_add,map_zero] using ha _ hp 0 _ h₀
  intro m
  have h : LandsIn (u (m • a)).left
      ((L.mul (L.pull (translation (u a)).left).inv).opens (j m,j (m+1))) := by
    refine landsIn_inf.mpr ⟨hj m,landsIn_preimage.mpr ?_⟩
    simpa [succ_nsmul,← Over.comp_left,comp_add] using hj (m+1)
  refine ⟨(hw.2 _ _ _ h).unit,?_⟩
  have hbase := hw.1.1 _ (ofHom (algebraMap O ℂ)) (u (m • a)).left h
  change w _ _ (specMap (algebraMap O ℂ) ≫ (u (m • a)).left) = _ at hbase
  have he := hc (m • a) _ (j (m+1)) (ht m) (by rw [← succ_nsmul]; exact ht _)
  rw [← succ_nsmul] at he
  simpa [x,atGeneric,ValuativeArc.genericPt_eq,-map_nsmul,hbase] using he


end Colmez.Local.ThetaLift
