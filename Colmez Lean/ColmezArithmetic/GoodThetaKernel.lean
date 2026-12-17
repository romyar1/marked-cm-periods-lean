import ColmezArithmetic.GoodThetaSection

/-!
# The polarization kernel after a CM pullback
-/

noncomputable section
namespace Colmez.Local.ThetaLift


open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory

variable {S : Scheme.{0}} {A : Over S} [AddObj A] {I : Type} (L : LineBundle A.left I)
    {R : Type} [CommRing R] [ModuleObj R A] (β δ : R)
    (hr : ∀ x y : A ⟶ A, L.picClass.pairing (β • x) y = L.picClass.pairing x (δ • y))

include hr in
theorem pairing_pull_zero (x : A ⟶ A) (hx : δ • (β • x) = 0) :
    (L.pull (β • 𝟙 A).left).picClass.pairing x (𝟙 A) = 0 := by
  have : IsAdditive (β • 𝟙 A) := isAdditive_of_universal (by simp [ModuleObj.comp_smul,smul_add])
  change (L.picClass.pull (β • 𝟙 A).left).pairing x (𝟙 A) = 0
  rw [pairing_comp,ModuleObj.comp_smul,Category.comp_id,Category.id_comp,
    pairing_comm,hr,hx]
  simp [Pic.pairing]

include hr in
theorem pairing_pull_torsion {n : ℕ} (he : δ * β = n)
    {z : 𝟙_ (Over S) ⟶ A} (hz : n • z = 0) :
    (L.pull (β • 𝟙 A).left).picClass.pairing (toUnit A ≫ z) (𝟙 A) = 0 := by
  apply pairing_pull_zero L β δ hr
  rw [← mul_smul,he,Nat.cast_smul_eq_nsmul,← AddMonObj.comp_nsmul,hz,AddMonObj.comp_zero]


end Colmez.Local.ThetaLift
