import ColmezArithmetic.GoodThetaKernel

/-!
# Normalized translation on the pullback by a CM endomorphism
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
    {R : Type} [CommRing R] [ModuleObj R A] (β δ : R)
    (hr : ∀ x y : A ⟶ A, L.picClass.pairing (β • x) y = L.picClass.pairing x (δ • y))
    (Q : V →L[ℂ] V) (hQ : ∀ z, atGeneric u z ≫ (β • 𝟙 A).left = atGeneric u (Q z))
    (hl : ∀ l ∈ Λ, Q l ∈ Λ)

include hol hker hB ha hr hQ hl in
theorem translated_pull
    {n : ℕ} (hn : n ≠ 0) (he : δ * β = n) (hp : n • a ∈ Λ)
    (hχ : ∀ l ∈ Λ, IsOfFinOrder (χ l)) (s : L.H0 O) :
    ∃ r : (L.pull (β • 𝟙 A).left).H0 O,
      ∀ z i j, LandsIn (atGeneric u (Q z)) (L.opens i) →
        LandsIn (atGeneric u (Q z + Q a)) (L.opens j) →
        F.value (Q z) i * r.val i (of ℂ) (atGeneric u z) =
          exp (-(B (Q a) (Q z) + B (Q a) (Q a) / 2)) *
            (F.value (Q z + Q a) j * s.val j (of ℂ) (atGeneric u (Q z + Q a))) := by
  let f := (β • 𝟙 A).left
  let G := F.pull f Q hQ
  have hz : n • u a = 0 := by rw [← map_nsmul]; exact hker _ hp
  have hk := pairing_pull_torsion L β δ hr he hz
  let b : (L.pull f).H0 O := pullSections (f := f) (RingHom.id O) (by simp [f]) rfl s
  obtain ⟨r,hr'⟩ := translated_section u G a hker (F.pull_multiplier f Q hQ hl ha)
    (AnalyticFrame.pull_appell Q hl hB) hol hn hp (hχ _ (hl _ hp)) hk b
  refine ⟨r,fun z i j hi hj => ?_⟩
  rw [← map_add] at hj ⊢
  have h := hr' z i j ((AnalyticFrame.pull_inside f Q hQ).mpr hi)
    ((AnalyticFrame.pull_inside f Q hQ).mpr hj)
  change F.value (Q z) i * r.val i (of ℂ) (atGeneric u z) =
    exp (-(B (Q a) (Q z) + B (Q a) (Q a) / 2)) *
      (F.value (Q (z+a)) j * s.val j (of ℂ) (atGeneric u (z+a) ≫ f)) at h
  rw [show atGeneric u (z+a) ≫ f = _ from hQ (z+a)] at h
  exact h


end Colmez.Local.ThetaLift
